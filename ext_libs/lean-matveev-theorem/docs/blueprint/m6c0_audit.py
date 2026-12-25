from math import *

def lCn(n, k):  # log C(n, kappa)
    return log(16) - lgamma(n + 1) - log(k) + n + log(2*n + 1 + 2*k) + log(n + 2) + (n + 1)*log(4*(n + 1)) + k*log(e*n/2)
def xi0(v, k):
    return 1 if v == 0 else (1.5 if v == 1 else 3.1**v * v**k / k)
def lxi0(v, k):
    return 0 if v == 0 else (log(1.5) if v == 1 else v*log(3.1) + k*log(v) - log(k))
def eta(n, k): return exp(1 + (n + 0.53)/k)
def lxi(n, k):  # log xi
    return log(8) - lgamma(n + 1) + log(n + 2.1) + (n + 1)*log(2*(n + 1)) + k*log(0.5*n*eta(n, k))
def eps(n, k):
    lx = lxi(n, k)
    e0 = 3*n**3 * exp(-lx)
    e1 = exp(lxi0(n, k) - lx) / 2
    e2 = 1/(4*(n + 1)*(2.25*n + 1.5*log(n) + 13))
    return e0, e1, e2
def C0(n, D=1.0): return 4.4*n + 7 + 5.5*log(n) + 2*log(D) + log(log(e*D))

NS = list(range(2, 601))
res = {}
def rec(name, val, n, k):
    # val = margin; > 0 means the claim holds
    if name not in res or val < res[name][0]:
        res[name] = (val, n, k)

for k in (1, 2):
    for n in NS:
        e0, e1, e2 = eps(n, k)
        et = eta(n, k)
        lx = lxi(n, k)
        X = (2*n + 1)/k + 2 + 1/et
        # §12 size claims
        rec('xi > 1.2e5 (log margin)', lx - log(1.2e5), n, k)
        rec('eps0 < 2e-4', log(2e-4) - (log(3*n**3) - lx), n, k)
        rec('eps1 < 1e-4', log(1e-4) - (lxi0(n, k) - lx - log(2)), n, k)
        rec('eps2 < 5e-3', log(5e-3) - log(e2), n, k)
        rec('2xi/xi0(n) > 1.3e4', log(2) + lx - lxi0(n, k) - log(1.3e4), n, k)
        rec('2xi/(2(n+1)xi0(n-1)) > 2.8e4', log(2) + lx - log(2*(n+1)) - lxi0(n-1, k) - log(2.8e4), n, k)
        # (12.1) first and second
        L1 = 2*(n + 2)*((2*n + 1)/k + 2)
        R1 = exp(0.53)*(n + 2.1)*(X + n*e1)*(1 + 2*e2)
        rec('(12.1a) ratio-1', L1/R1 - 1, n, k)
        L2 = n + 2.1
        R2 = (1 + 2*e2)*((1 + e0)*(1 + n*e1))**(n + 1)*(n + 2 + 2*n*e2 + 3*n*e1)
        rec('(12.1b) ratio-1', L2/R2 - 1, n, k)
        # (12.2) vs (2.3): C(n) / (2^{n+1} xi (X + n eps1)) > 1
        r23 = exp(lCn(n, k) - (n + 1)*log(2) - lx) / (X + n*e1)
        rec('(12.2) contradicts (2.3): ratio-1', r23 - 1, n, k)
        # (17.7) bracket and (18.5) bracket (must be < 0)
        rec('(17.7) -(n+1/4*2.1-(n+0.53))', -(n + 0.25*2.1 - (n + 0.53)), n, k)
        rec('(18.5) -bracket', -(n*(1 + e2) + 0.25*(2 + n*e1) - (n + 0.53)), n, k)
        # Delta_2 vs (12.2) as printed: need (1/k)(1+2e2)(2n+1+2n e1+k/eta+2k) < X + n e1
        lhs = (1/k)*(1 + 2*e2)*(2*n + 1 + 2*n*e1 + k/et + 2*k)
        rec('Delta2 vs (12.2) as printed', (X + n*e1) - lhs, n, k)
        # Delta_2 vs the negation of (2.3) (what the proof may assume)
        Kc = exp(lCn(n, k) - (n + 1)*log(2) - lx)
        rec('Delta2 vs negation of (2.3)', Kc - lhs, n, k)
        # §20 (19.1) for nu < n: f(nu) >= 0 (D = 1, C0 minimal)
        c1 = 2*(n + 1)*(1 + e0)
        fmin = min(log(3*2**min(n+2, 1000)*n**5*C0(n)/(exp(3)*(v + 1)**3*c1)) + v*log(6*n**5/(3*e*(v + 1)**2))
                   if n < 900 else (n + 2)*log(2) + log(3*n**5*C0(n)/(exp(3)*(v+1)**3*c1)) + v*log(6*n**5/(3*e*(v + 1)**2))
                   for v in range(0, n))
        rec('(19.1) nu<n: min f(nu)', fmin, n, k)
        # nu = n: 2n^2/(e^5 (n+1)^2) (6n^3/e)^n >= 1
        rec('(19.1) nu=n (log)', log(2*n**2/(exp(5)*(n + 1)**2)) + n*log(6*n**3/e), n, k)
        # (20.3): g(nu) <= 1/2 (4e^2)^{n-nu}
        gm = min((n - v)*log(4*e**2) - log(2) - (5.5 + log(v + 1) + 1.25*log(v) - (n + 1.5)*log(2) - 2*log(n)
                 + (v/2)*log(4*e**2*v**4/(9*pi*n**8)))
                 for v in range(1, n + 1))
        rec('(20.3) min log margin', gm, n, k)
        # C(n)/C(n-1) > 4e(1+1/n)^{n+2}
        rec('C ratio', lCn(n, k) - lCn(n - 1, k) - log(4*e) - (n + 2)*log(1 + 1/n), n, k)
        # (6.3) from (6.2), D = 1
        lW = log(1.5*e*1.98) + lCn(n, k) + log(C0(n)) - log(n) - lxi0(n - 1, k)
        rec('(6.3) W0 lower bound (D=1)', lW - (2.25*n + 1.5*log(n) + 13), n, k)
        # (15.7) first bracket <= e^{(n-0.6)C0} with gamma D = N D = 1 (worst), 2c1W0 >= 1/eps2
        lb = (log(2*(1 + e1)) - k*log(0.5*n*et) + lx - log(c1) + n*(log(20*n) + lx - lxi0(n, k) - 1)
              + (n - 1)*log(e2))
        rec('(15.7) first bracket (log margin)', (n - 0.6)*C0(n) - lb, n, k)
        # Lemma 14.2 coefficient: (n-0.5)/2 + 0.3 < n
        rec('Lemma 15.2 coeff', n - ((n - 0.5)/2 + 0.3), n, k)

w = max(len(k) for k in res)
for name, (val, n, k) in res.items():
    flag = 'OK ' if val > 0 else 'FAIL'
    print(f'{flag} {name:<{w}}  worst margin {val: .4g}  at n={n}, kappa={k}')
