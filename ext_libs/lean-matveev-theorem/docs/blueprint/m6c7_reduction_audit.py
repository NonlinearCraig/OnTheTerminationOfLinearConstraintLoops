import sys
sys.path.insert(0,'docs/blueprint')
exec(open('docs/blueprint/m6c0_audit.py').read().split('NS = list')[0])
from math import *
# reduction: B >= f * C(n) D^2 (Omega/A_n) C0 W0, with (5.2) for n-1 logs:
# Omega/A_n >= 1/(xi0(n-1) D ln(e^{n+3} D)). Check (6.2): B >= 1.98 C C0 D/(n xi0(n-1)),
# i.e. f * W0 / ln(e^{n+3}D) >= 1.98/n,  W0 = ln(1.5 e B D ln(eD)) with B >= f C D C0 W0/(xi0 ln(e^{n+3}D))
worst={}
for f_label,fn in (("0.5/n",lambda n:0.5/n),("0.99/n",lambda n:0.99/n)):
  for k in (1,2):
    for n in range(2,601):
      for D in (1.0, 10.0, 1e3, 1e6, 1e12):
        f=fn(n); lD=log(D); lE=n+3+lD
        # fixed point lower bound for W
        W=10.0
        for _ in range(100):
            lB=log(f)+lCn(n,k)+lD+log(C0(n,D))+log(W)-lxi0(n-1,k)-log(lE)
            W=log(1.5*e)+lB+lD+log(log(e*D))
        m62=log(f*W/lE)-log(1.98/n)
        # (6.3): W0 >= 2.25n+1.5ln n+13+2lnD
        m63=W-(2.25*n+1.5*log(n)+13+2*lD)
        key=(f_label)
        for nm,val in (("62",m62),("63",m63)):
          kk=(f_label,nm)
          if kk not in worst or val<worst[kk][0]: worst[kk]=(val,n,k,D)
for kk,v in sorted(worst.items()): print(kk,v)
