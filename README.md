# Stability of a four-site Weber inequality near an antipodal pair

Consider unit vectors \(x,y,z,w\) in a real inner product space. Write
\(v=x+y+z+w=2pe\), with \(\|e\|=1\) and \(0\le p<1\). For each \(s\in[0,p]\) put
\[
 N(u)=\frac{u-se}{\|u-se\|},\quad
 T=N(x)+N(y)+N(z)+N(w)-2(p-s)e,\quad
 m=\min\{4(1-p^4),\,2p^2\}.
\]
All denominators are positive. We prove two estimates.

1. If \(w=-z\), then \(\|T\|^2\le(4-m)s^2\).
2. If \(4(2+3p)\|z+w\|<p(1-p)m\), then \(\|T\|<2s\) for every \(0<s\le p\).

Both statements are invariant under relabeling of the four sites. Neither uses a convex hull assumption. With \(s=tp\), the norm bound \(\|T\|\le2s\) is the formulation of [Paradox's question on MathOverflow](https://mathoverflow.net/questions/516643) in terms of unit directions. For admissible data in that question, \(p<1\) follows from the hypotheses. Indeed, convex weights \(a_i\) representing zero satisfy \(a_i\le1/2\) by the triangle inequality. Thus \(v=\sum_i(1-2a_i)x_i\) with nonnegative coefficients summing to two. Equality in \(\|v\|\le2\) would force every site with positive coefficient to equal \(e\), causing a collision at \(t=1\). The case \(v=0\) gives equality throughout. The general case of the original question remains open in this work.

## The comparison vector

Set \(d=(1-2sp+s^2)^{1/2}\). It satisfies \(1-s\le d\le 1\), \(d\ge1-ps\), and \(d^2\ge1-p^2\). Put
\[
 b=(p-s)(2p-s),\qquad a=\frac{2b}{d(1+d)}.
\]
Then \(d(as+2(p-s))=2(p-s)\) and \(0\le b\le a\le2p^2\). For the last inequality,
\[
 p^2d(1+d)-b\ \ge\ p^2(2-3ps+s^2)-b
 =s(1-p^2)(3p-s)\ge0 .
\]

Write \(u=N(z),\,u'=N(-z)\), \(H=u+u'\) and \(d_\pm=\|\pm z-se\|\). Two bounds control this pair,
\[
 (1+s^2)\|H\|^2\le4s^2,\qquad
 \|H\|^2\le-2s\langle e,H\rangle.
\]
For the first, \(d_+u+d_-u'=-2se\) and \(d_+^2+d_-^2=2(1+s^2)\) imply \(\langle u,u'\rangle\le0\). Expanding the difference gives \(4s^2-(1+s^2)\|H\|^2=-(d_+-d_-)^2\langle u,u'\rangle\). For the second, taking the inner product of the vector identity with \(H\) yields \(-2s\langle e,H\rangle=(d_++d_-)\|H\|^2/2\), and \(d_++d_-\ge2\).

It follows that \(R=as e+H\) satisfies
\[
 \|R\|^2\le a^2s^2+(1-a)\|H\|^2\le(4-m)s^2 .
\]
Indeed, if \(a\ge1\), the right side of the first bound is at most \(4p^4s^2\). If \(a\le1\), use the first pair bound and
\[
 (4-2p^2-a^2)(1+s^2)-4(1-a)\ge0.
\]
The left side increases from \(b\) to \(a\), since its difference is \((a-b)(4-(1+s^2)(a+b))\ge0\). At \(b\), it equals
\[
 (p-s)^2\big[6-(1+s^2)(2p-s)^2\big]+2s^2(1-p^2)\ge0,
\]
using \((1+s^2)(2p-s)^2\le (1+s)(2-s)^2\le4\).

When \(w=-z\), we have \(x+y=2pe\), so \(\|x-se\|=\|y-se\|=d\). This follows by expanding \(\|2pe-x\|^2=1\) for \(p>0\), while \(p=0\) forces \(s=0\). Hence \(T=R\), proving the first estimate.

**Sharpness for large \(p\).** For fixed \(0<p<1\) in the Euclidean plane choose orthogonal unit vectors \(e,f\) and take \(x,y=pe\pm\sqrt{1-p^2}f\), \(z=e\), \(w=-e\). For every positive \(s\le p\) we have \(H=0\) and \(\|T\|^2/s^2=a^2\). As \(s\) tends to zero from above, \(d\to1\) and \(a\to2p^2\). Thus any uniform coefficient in place of \(m\) is at most \(4(1-p^4)\). Our bound attains this value for \(p^2\ge(\sqrt{17}-1)/4\). This limiting argument is a paper corollary.

## Full-segment stability

For general \(w\) put \(B=z+w\), \(D=\|B\|\), and \(h_u=\langle u,e\rangle\). The two identities
\[
 h_x+h_y-2p=-\langle B,e\rangle,\qquad
 2p(h_x-h_y)=\langle x-y,B\rangle
\]
give \(p(|h_x-p|+|h_y-p|)\le D\). Here we used \(|c|+|d'|=\max(|c+d'|,|c-d'|)\) for real scalars. For \(u=x,y\), write \(d_u=\|u-se\|\) and \(L_u=N(u)-d^{-1}(u-se)\). Then
\[
 (1-p)\|L_u\|\le d^2\|L_u\|=d|d-d_u|
 \le |d^2-d_u^2|=2s|h_u-p|.
\]
Consequently \(p(1-p)(\|L_x\|+\|L_y\|)\le2sD\).

To estimate the residual of the second pair, let \(u=N(w),\,u'=N(-z)\), \(\lambda=\|w-se\|\), \(\mu=\|-z-se\|\). Since
\(B=\lambda u-\mu u'\),
\[
 D^2=(\lambda-\mu)^2+\lambda\mu\|u-u'\|^2,\quad
 (\lambda+\mu)|\lambda-\mu|=2s|\langle B,e\rangle|.
\]
Both lengths are at least \(1-p\) and \(|1-\lambda|\le s\). The identity
\(u-u'-B=(1-\lambda)(u-u')+(\mu-\lambda)u'\)
therefore gives \((1-p)\|u-u'-B\|\le 2sD\).
Also \((1-p)\|B-d^{-1}B\|\le sD\) by \(1-s\le d\le1\).
Adding the errors in
\[
 T=R+L_x+L_y+(u-u'-B)+(B-d^{-1}B)
\]
yields \(p(1-p)\|T-R\|\le(2+3p)sD\). Finally \(\|R\|\le(2-m/4)s\) by squaring. The stated condition on \(D\) ensures \(\|T-R\|<ms/4\) when \(s>0\).

## Example and scope

For \(p=0.99\), the second estimate covers every \(D\le 0.00007\), regardless of the angle of \(z\) to the axis. Here \(m=0.15761596\), and \(4(2+3p)D\le0.0013916<0.001560398004\). This includes configurations without an antipodal pair satisfying the convex hull condition. Take orthonormal \(e,f,g\), let
\(c(u)=(1-u^2)/(1+u^2)\), \(j(u)=2u/(1+u^2)\),
and put \(u=0.001,\ v'=0.000999\).
Set \(z=c(u)e+j(u)g,\ w=-c(v')e-j(v')g\).
Then \(0<D=2(u-v')/\sqrt{(1+u^2)(1+v'^2)}<0.000002\).
Set \(q=pe-(z+w)/2,\ x,y=q\pm\sqrt{1-\|q\|^2}f\).
We have \(\|q\|<0.991\), so the four unit sites are well defined.
For \(K=c(v')j(u)-c(u)j(v')>0\),
\[
 x+y+\big(1+2p\,j(v')/K\big)z+\big(1+2p\,j(u)/K\big)w=0 .
\]
Dividing by the coefficient sum gives positive convex weights. The affine hull contains zero and the sites span three dimensions, so the sites are affinely independent. The strict inequalities persist on a relative open neighborhood in \((S^2)^4\).

## Relation to earlier work

The [registered endpoint theorem](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000032&version=1) proves the endpoint and a terminal interval for the original convex-hull problem. The present proof uses a paired directional identity and controls the discrepancy throughout the segment for a restricted class. It does not use the endpoint theorem. Our earlier internal analysis already treated an exact antipodal pair qualitatively. The quantitative estimate, the explicit neighborhood and the Lean proofs are the contributions of this draft.

See [Solution.lean](Solution.lean) for the two stated estimates. The translation to the question, the sharpness argument, the example, and the comparison with earlier work are explanatory material. The challenge file contains the target statements with proof placeholders.


## Provenance and verification

The endpoint project is [PALOMAR-2026-12-23-000032, version 1](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-23-000032&version=1), at [5ce6e4c](https://github.com/Ranbaixin/four-point-weber/commit/5ce6e4c3fe9e27b7ef8ceaddb0006282b31584a1). No theorem from it is imported here. Our unpublished project notes also gave a sufficient margin \(7p^2(1-p^2)/4\) for an opposite pair and a smaller neighborhood. Both entries in the new minimum exceed this earlier margin when \(0<p<1\). The first follows from \(4(1+p^2)>7p^2/4\) after division by \(1-p^2\), and the second from \(2>7(1-p^2)/4\) after division by \(p^2\).

The problem also appears on [Math Stack Exchange](https://math.stackexchange.com/questions/5153729). For background on estimates for normalized vectors, see [Pečarić and Rajić](https://files.ele-math.com/articles/mia-10-44.pdf). We use direct identities for the paired vectors. No claim of priority is made.


## Reproduction

Use the pinned toolchain and dependencies in the repository. The target names and the allowed axioms are in [comparator.json](comparator.json). The statement template is [Challenge.lean](Challenge.lean) and the proofs are in [Solution.lean](Solution.lean). The local checks used Lean default, Lean paranoid, lean4lean, nanoda, con-leche and con-ron. The mathematical development, Lean implementation and drafting used OpenAI Codex. A separate automated reviewer checked the declared scope.
