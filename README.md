# The Rokowska–Schinzel theorem on distinct factorials mod p in Lean 4: Palomar entry

A [Palomar](https://palomar-registry.org/) submission of a complete Lean 4 / Mathlib proof of a 1960
theorem of B. Rokowska and A. Schinzel on primes $p$ for which $2!, 3!, \ldots, (p-1)!$ are
distinct modulo $p$. These primes come up in [Erdős problem #478](https://www.erdosproblems.com/478).
Such a prime $p > 5$ must satisfy $p \equiv 5 \pmod 8$, $(\frac{5}{p}) = -1$ and
$(\frac{-23}{p}) = 1$, and the one nonzero residue that the factorials miss is $-(\frac{p-1}{2})!$.
No such prime is known. The main question of problem #478 is open; this entry does not address it.

Submissions go through the form at https://submit.palomar-registry.org/.

## The statement

`Challenge.lean` imports Mathlib only:

```lean
theorem Erdos478RS.erdos_478_rokowska_schinzel :
  ∀ p : ℕ, p.Prime → 5 < p →
    Set.InjOn (fun k : ℕ => (k.factorial : ZMod p)) (Set.Icc 2 (p - 1)) →
      p % 8 = 5 ∧ ¬ IsSquare (5 : ZMod p) ∧ IsSquare (-23 : ZMod p) ∧
      ∀ x : ZMod p, x ≠ 0 →
        ((∀ k ∈ Finset.Icc 2 (p - 1), (k.factorial : ZMod p) ≠ x) ↔
          x = -(((p - 1) / 2).factorial : ZMod p))
```

The hypothesis says that $k \mapsto k! \bmod p$ is injective on $\lbrace 2, \ldots, p-1\rbrace$. Since $p > 5$,
`¬ IsSquare (5 : ZMod p)` is the Legendre symbol condition $(\frac{5}{p}) = -1$. Since
$p \equiv 5 \pmod 8$ rules out $p = 23$, `IsSquare (-23 : ZMod p)` is $(\frac{-23}{p}) = 1$. The
last clause says that a nonzero residue is missed by all of $2!, \ldots, (p-1)!$ exactly when it
equals $-(\frac{p-1}{2})!$. The division `(p - 1) / 2` is exact because $p$ is odd.
formal-conjectures has no declaration for this theorem; the type is the statement approved and
locked before the proof was written, unchanged.

Edge cases:

- The list starts at $2!$ because with $1!$ the hypothesis would always fail. Wilson's theorem
  gives $(p-1)! \equiv -1$, hence $(p-2)! \equiv 1 = 1!$.
- $p = 5$ is excluded. There $2!, 3!, 4! \equiv 2, 1, 4$ are distinct, $5 \equiv 5 \pmod 8$ and the
  missing residue is $3 \equiv -2!$, but $5 \equiv 0$ is a square and $-23 \equiv 2$ is not.
- $p = 7$ does not satisfy the hypothesis, since $3! = 6$ and $6! = 720 \equiv 6 \pmod 7$.
- No prime $p > 5$ satisfying the hypothesis is known. Trudgian found none below $10^9$, and
  Andrejić and Tatarevic none below $10^{11}$. It is conjectured that none exists, so the theorem
  constrains a set that is conjecturally empty. It is not vacuous in Lean, since the hypothesis is
  not known to be false.

## Layout

- `Challenge.lean`: the statement above, with `sorry`.
- `Solution.lean`: the same theorem, proved by `Erdos478RS.rokowska_schinzel`.
- `Erdos478RS/Statement.lean`: `Erdos478RS.statement`, whose body is the type above.
- `Erdos478RS/Cubic.lean`: if $y^3 - y - 1$ has no root modulo $p$, then $-23$ is a square
  (105 lines).
- `Erdos478RS/Proof.lean`: the proof (299 lines).
- `comparator.json`, `formalization.yaml`: Palomar metadata.

## The proof

Write $m = (p-1)/2$.

1. Reflection. Wilson's theorem gives $k!\thinspace (p-1-k)! \equiv (-1)^{k+1}$ for $0 \le k \le p - 1$. At
   $k = m$ this is $(m!)^2 \equiv (-1)^{m+1}$.
2. Collisions. If $a < b \le p - 1$ with $b \ge 2$ and $a! \equiv b!$, the hypothesis and
   $(p-2)! \equiv 1$ force $a \le 1$ and $b = p - 2$.
3. $m$ is even. If $m$ were odd, then $(m!)^2 \equiv 1$, so $m!$ would equal $(p-2)! \equiv 1$ or
   $(p-1)! \equiv -1$, a collision.
4. The missing residue. The $p - 2$ factorials are distinct and nonzero, so they miss exactly one
   nonzero residue $r$. The product of all nonzero residues is $-1$, so $r$ times the product of
   all the factorials is $-1$. Pairing $k$ with $p - 1 - k$ evaluates that product as
   $m!\thinspace (-1)^{m/2}$. Since $(m!)^2 \equiv -1$, the case $m/2$ even gives $r \equiv m!$, which is
   not missing. So $m/2$ is odd, $p = 2m + 1 \equiv 5 \pmod 8$ and $r \equiv -m!$.
5. $5$ is not a square. If $s^2 \equiv 5$, then $x = (s-1)/2$ satisfies $x(x+1) \equiv 1$, and the
   least representative $j + 1$ of $x$ gives $(j+2)! \equiv j!$. Step 2 would then give
   $p = j + 4 \le 5$.
6. $-23$ is a square. A root of $x(x+1)(x+2) \equiv 1$ gives $(j+3)! \equiv j!$ in the same way.
   So the cubic $y^3 - y - 1$, which is $x(x+1)(x+2) - 1$ at $y = x + 1$, has no root modulo $p$.
   Take a root $a$ in the algebraic closure of $\mathbb F_p$. The Frobenius map $t \mapsto t^p$
   permutes the roots $a$, $a^p$, $a^{p^2}$ cyclically, so the product of their differences is
   fixed by it and lies in $\mathbb F_p$. Its square is the discriminant of $y^3 - y - 1$, which
   is $-23$. This is the case of the Voronoi–Skolem theorem that the 1960 note cites.

This repository is a port of
[erdos478-rokowska-schinzel-lean](https://github.com/tunaovul/erdos478-rokowska-schinzel-lean/tree/77b3cee805206065a75318a74a48bb8a28ea2063)
(Lean v4.33.1, in a project that takes its Mathlib from formal-conjectures; the proof itself imports
Mathlib only) to Lean v4.35.0, Mathlib `v4.35.0` alone, and the module system. The mathematical
argument and the proof text are unchanged. The only change is in the module headers: every file
starts with `module`, uses `public import`, and opens `@[expose] public section`.

## Checking

```text
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh     # Linux with bubblewrap, as in Palomar's CI
```

`#print axioms Erdos478RS.erdos_478_rokowska_schinzel` gives exactly `propext`, `Classical.choice`
and `Quot.sound`.

## Provenance and AI use

The proof was written by AI agents (Claude Fable 5.2 for the proof, in a blind attempt given only
the locked statement; Claude Opus 5.5 for orchestration, cleanup and this port) in Claude Code,
inside a research harness with a locked statement, kernel-checked verification and standard axioms
only. No human wrote the Lean proof; the human maintainer chose the target and approved the formal
statement before any proving. The statement was written from secondary sources (Guy's *Unsolved
Problems in Number Theory* and Trudgian's paper) and later compared with the 1960 note, which it
matches. See `formalization.yaml` for details.

The mathematics is Rokowska's and Schinzel's. One of the four conclusions, that $5$ is not a
square, also follows from an earlier Lean result:
[`Erdos478FactorialCollisions.lean`](https://github.com/vincentkoc/solved-conjectures/blob/e7ad3b75c49035de9080878d293723e4cb8c8c18/research/erdos/478/Erdos478FactorialCollisions.lean)
in vincentkoc/solved-conjectures proves $|A_p| \le p - 4$ for every prime $p > 5$ such that $5$ is
a square modulo $p$, where $A_p = \lbrace k! \bmod p : 1 \le k < p\rbrace$.

## References

- B. Rokowska and A. Schinzel, *Sur un problème de M. Erdös*, Elem. Math. 15 (1960), 84–85.
  [e-periodica](https://www.e-periodica.ch/view/edm-001/1960/15/144)
- T. Trudgian, There are no socialist primes less than $10^9$, Integers 14 (2014), A63.
  [arXiv:1310.6403](https://arxiv.org/abs/1310.6403)
- V. Andrejić and M. Tatarevic, *On distinct residues of factorials* (2016).
  [arXiv:1603.04086](https://arxiv.org/abs/1603.04086)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer (2004), problems A2 and F11.
- [Erdős problem #478](https://www.erdosproblems.com/478)

## Licence

Apache-2.0 (`LICENSE`).
