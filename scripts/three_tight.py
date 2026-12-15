"""Integer upper bound in JSP300.ThreeTight."""
def limit(b):
    if b%2==0:
        U,V = (2**114,81) if b>=16 else (2**111,9)
    else:
        U,V = (2**108,3) if b>=16 else (3*2**105,1)
    if b%3==0:
        U*=27
        V*=32768
    return (U-1)//(V*b**3)+1
