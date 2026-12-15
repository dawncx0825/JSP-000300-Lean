"""Generate or check the two disjoint groups below 257, one process at a time."""
import argparse,os,subprocess,sys,time
from pathlib import Path
from sieve_heads_run import emit,merge
from sieve_heads import generate

GROUPS=((64,128,4),(128,257,6))

def main():
    p=argparse.ArgumentParser()
    p.add_argument('--generate-only',action='store_true')
    p.add_argument('--after',type=int,help='wait for the indicated sieve_heads_all.py process')
    args=p.parse_args()
    if os.nice(0)<15:os.nice(15-os.nice(0))
    os.environ['LEAN_NUM_THREADS']='1'
    if args.after:
        print('waiting for the upper interval driver',args.after,flush=True)
        while True:
            cmd=subprocess.run(['ps','-o','args=','-p',str(args.after)],capture_output=True,text=True)
            if cmd.returncode or 'sieve_heads_all.py' not in cmd.stdout:break
            time.sleep(60)
    for lo,hi,stride in GROUPS:
        print('group',lo,hi,'stride',stride,time.strftime('%F %T'),flush=True)
        if args.generate_only:
            starts=list(range(lo,hi,stride))
            for x in starts:
                emit(f'SieveHeads{x}Part',generate,x,min(hi,x+stride),compact=True,suffix='Part')
            emit(f'SieveHeads{lo}',merge,lo,hi,starts)
        else:
            runner=Path(__file__).with_name('sieve_heads_run.py')
            subprocess.run([sys.executable,str(runner),str(lo),str(hi),'--stride',str(stride)],check=True)
        print('prepared' if args.generate_only else 'checked',lo,hi,time.strftime('%F %T'),flush=True)
if __name__=='__main__':main()
