"""Check the last finite step of the four-times-2224 bound."""
z = 167772161
factors = {1:1483,4:5,16:85121,64:5,223:557,256:7,892:13,1024:5}
eligible = set()
for odd in (1,223):
    k = odd
    while k < 2224:
        eligible.add(k)
        k *= 4
assert eligible == set(factors)
for k in sorted(eligible):
    p = 4*z*k-1
    d = factors[k]
    assert 1 < d < p and p%d == 0
    print(k,p,d,p//d)
print('Every simple donor p satisfies p+1 >=',8896*z)
