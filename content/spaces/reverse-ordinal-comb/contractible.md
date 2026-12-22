---
value: true
status: lean
lean: instance
---
## Proof

Let $r$ send both points at level $\alpha$ to $x_\alpha$.
For every open set $V$ its inverse image is
$\bigcup_{x_\alpha\in V}U_\alpha$, so $r$ is continuous.
For $f$ either the identity or the constant map with value $x_0$,
every neighbourhood of $r(z)$ contains $f(z)$.

Thus $H(z,t)=f(z)$ for $t<1$ and $H(z,1)=r(z)$ defines a homotopy
from $f$ to $r$. Indeed the inverse image of $V$ is the open set
$$
(f^{-1}(V)\times[0,1))\cup(r^{-1}(V)\times[0,1]).
$$
Following the first homotopy by the reverse of the second contracts
the space to $x_0$. $\blacksquare$
