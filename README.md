# Non-oscillation of Real Analytic Gradient Trajectories

[arXiv:2612.21513](https://arxiv.org/abs/2612.21513) · [Preprint (PDF)](paper/nonoscillation.pdf) · [TeX source](paper/nonoscillation.tex) · [Lean statement](formal/Problem.lean#L95) · [Lean proof](formal/Answer.lean#L140) · [Verification guide](VERIFY.md)

This preprint presents a proof of the strong gradient conjecture attributed to Robert Moussu. The argument applies in every finite dimension, including at critical points where the Hessian vanishes. **The Lean formalization takes two theorems of o-minimal geometry as explicit hypotheses.** Their statements and references are given below.

## Main result

Let $(M,g)$ be a real analytic Riemannian manifold of finite dimension and let $f\colon M\to\text{ℝ}$ be real analytic. Suppose a continuous trajectory $\gamma\colon[0,\infty)\to M$ satisfies

```math
\dot{\gamma}(t)=\nabla_g f(\gamma(t))\quad(t>0),
\qquad \omega(\gamma)=\lbrace P_{\ast}\rbrace.
```

For each real analytic function germ $H$ at $P_{\ast}$, the sign of $H\circ\gamma$ eventually stabilizes.

```math
\exists T_H\ge 0,\quad \exists \sigma\in\lbrace -1,0,1\rbrace,\quad
\forall t\ge T_H,\qquad \mathrm{sgn}(H(\gamma(t)))=\sigma.
```

Choose a neighborhood $U$ of $P_{\ast}$ where $H$ is analytic. For every $T\ge 0$ with $\gamma([T,\infty))\subseteq U$,

```math
\gamma([T,\infty))\subseteq H^{-1}(0)
\quad\text{or}\quad
\left|\lbrace t\ge T\mid H(\gamma(t))=0\rbrace\right|<\infty.
```

More generally, for any set germ $S$ definable in $\text{ℝ}_{\mathrm{an,pow}}$ in an analytic chart, the truth of $\gamma(t)\in S$ is eventually constant. The trajectory itself need not be definable.

## Which conjecture?

[Sanz (1998), pp. 1045–1046](https://www.numdam.org/item/10.5802/aif.1648.pdf#page=2) calls the local question about analytic hypersurfaces the **strong gradient conjecture**. [Kurdyka, Mostowski and Parusiński, §2](https://arxiv.org/pdf/math/9906212#page=6) attribute the **finiteness conjecture for the gradient** independently to Moussu and Kurdyka. They distinguish an analytic version about containment or finitely many intersections from a subanalytic version about finitely many connected components of the set of hitting times.

The distinction between a germ and a set on the entire trajectory matters. [The local theorem](formal/Statement.lean#L167) concerns tails in a representative neighborhood. [The all-time theorem](formal/Statement.lean#L73) applies to a closed analytic set on $M$.

## What Lean checks

[Problem.lean](formal/Problem.lean) imports only mathlib. It defines the real structure, the two premises and the target proposition. [Answer.solution](formal/Answer.lean#L140) proves [Problem.Claim](formal/Problem.lean#L129) with the premises as arguments.

1. [Miller's structure theorem](formal/Problem.lean#L55). The real field with restricted analytic functions and all fixed real powers is o-minimal and polynomially bounded. See [Miller (1994)](https://doi.org/10.1016/0168-0072%2894%2990048-5) and [van den Dries and Miller, §2.5](https://people.math.osu.edu/miller.1987/newg.pdf#page=9).
2. [One-variable preparation with parameters](formal/Problem.lean#L65). See [van den Dries and Speissegger, Theorem 2.1](https://citeseerx.ist.psu.edu/document?doi=cc8c9a2a0d6deea639b6548fd2b724f8dadeed0b&repid=rep1&type=pdf#page=3) and the [publication record](https://experts.illinois.edu/en/publications/o-minimal-preparation-theorems/).

The [verification guide](VERIFY.md) gives build instructions, a map from the paper to the Lean source and the scope of the saved checks. The two cited theorems have not been formalized here.

## Provenance

GPT-6.3 Astra, running in Codex, produced the mathematical proof, the Lean formalization, and the manuscript in their entirety.

This is a preprint for review. Feedback on the formulation, the two literature premises and the proof is welcome.
