"""Serial driver for the agreed 100-value groups, with resumable module checks."""
from pathlib import Path
import argparse,os,subprocess,sys,time

def stride(lo):
    if lo<600:return 10
    if lo<1800:return 20
    if lo<3000:return 25
    return 50

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--start',type=int,default=300)
    p.add_argument('--stop',type=int,default=4096)
    p.add_argument('--generate-only',action='store_true')
    args=p.parse_args()
    if args.start%100 or (args.stop!=4096 and args.stop%100) or not 300<=args.start<args.stop<=4096:
        p.error('Use agreed group endpoints, multiples of 100 or 4096 for the final end')
    if os.nice(0)<15:os.nice(15-os.nice(0))
    os.environ['LEAN_NUM_THREADS']='1'
    failures=[]
    runner=Path(__file__).with_name('sieve_heads_run.py')
    for lo in range(args.start,args.stop,100):
        hi=min(args.stop,lo+100)
        cmd=[sys.executable,str(runner),str(lo),str(hi),'--stride',str(stride(lo))]
        if args.generate_only:cmd.append('--generate-only')
        print('group',lo,hi,'stride',stride(lo),time.strftime('%F %T'),flush=True)
        status=subprocess.run(cmd).returncode
        if status:
            failures.append(lo)
            print('incomplete',lo,hi,status,flush=True)
            if status<0:break
        else:print('prepared' if args.generate_only else 'checked',lo,hi,time.strftime('%F %T'),flush=True)
    if failures:raise SystemExit('Incomplete groups: '+str(failures))
if __name__=='__main__':main()
