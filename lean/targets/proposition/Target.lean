import Mathlib

open scoped BigOperators Pointwise

/-- The uniform lattice-point count in Question 6.1, with the source integer coordinates. -/
def wishpool_target_prop : Prop :=
  ∀ (n k : ℕ), 3 ≤ n →
    let reflect (a : ZMod n) : Equiv.Perm (ZMod n) :=
      { toFun := fun i => a - i
        invFun := fun i => a - i
        left_inv := fun i => sub_sub_cancel a i
        right_inv := fun i => sub_sub_cancel a i }
    let group : Subgroup (Equiv.Perm (ZMod n)) :=
      Subgroup.closure {reflect 3, reflect 2}
    let rho : ZMod n → ℝ := fun i => (((i - 1).val + 1 : ℕ) : ℝ)
    let orbit : Set (ZMod n → ℝ) :=
      {x | ∃ g ∈ group, (fun i => rho (g.symm i)) = x}
    let hull := convexHull ℝ orbit
    let points := {x : ZMod n → ℤ // (fun i => (x i : ℝ)) ∈ (k : ℝ) • hull}
    let B := n * k
    let S : ℤ := ((n * (n + 1) / 2 : ℕ) : ℤ)
    let T : ℤ := ((n * (n - 1) / 2 : ℕ) : ℤ)
    let State := ℤ × ZMod n × ℕ × ℕ
    let values (m : ℕ) : List ℤ :=
      (List.range (2 * m + 1)).map fun (j : ℕ) => (j : ℤ) - m
    let advance (i : ℕ) (q : State) (v : ℤ) : State :=
      (q.1 + v, q.2.1 + (i : ZMod n) * (v : ZMod n),
        q.2.2.1 + v.natAbs, q.2.2.2 + (if 0 < v then 1 else 0))
    let nextRow (i : ℕ) (l : List State) : List State :=
      l.flatMap fun q => (values (B - q.2.2.1)).map (advance i q)
    let rows : ℕ → List State :=
      fun i => Nat.rec [(0, 0, 0, 0)] nextRow i
    let indices : Finset (ℤ × ℕ × ℕ) :=
      ((Finset.Icc (-(k : ℤ)) (k : ℤ)) ×ˢ (Finset.range (B + 1) ×ˢ
        Finset.range (n + 1))).filter fun q => B + 2 * q.2.2 < q.2.1 + n
    let terminalState (q : ℤ × ℕ × ℕ) : State :=
      ((n : ℤ) * q.1, ((T * q.1 - (k : ℤ) * S : ℤ) : ZMod n), q.2.1, q.2.2)
    let count := ∑ q ∈ indices, (rows n).countP (fun r => decide (r = terminalState q))
    Finite points ∧ Nat.card points = count
