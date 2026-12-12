-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S3.Combinatorics.Geometry.Permutohedra.OlairezCount

open scoped BigOperators Pointwise

/-- The publication uses product states. The upstream recurrence uses an inductive record. -/
private theorem olairezProductCount_eq_terminalSum (n k : ℕ) :
    (let B := n * k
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
     count) = OlairezCount.terminalSum n k := by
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
  change count = OlairezCount.terminalSum n k
  let encode (q : OlairezCount.State n) : State := (q.s, q.r, q.a, q.p)
  have hvalues (m : ℕ) : OlairezCount.values m = values m := rfl
  have hnext (i : ℕ) (l : List (OlairezCount.State n)) :
      (l.flatMap (fun q => (OlairezCount.values (B - q.a)).map
        (OlairezCount.step i q))).map encode = nextRow i (l.map encode) := by
    induction l with
    | nil => rfl
    | cons q l ih =>
      have hhead :
          ((OlairezCount.values (B - q.a)).map (OlairezCount.step i q)).map encode =
            (values (B - (encode q).2.2.1)).map (advance i (encode q)) := by
        simp only [hvalues, List.map_map, Function.comp_def, encode, advance, OlairezCount.step]
      simp only [nextRow, List.flatMap_cons, List.map_cons, List.map_append, hhead]
      exact congrArg (fun tail => (values (B - (encode q).2.2.1)).map
        (advance i (encode q)) ++ tail) ih
  have hrows (i : ℕ) : (OlairezCount.contributions n B i).map encode = rows i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (((OlairezCount.contributions n B i).flatMap (fun q =>
        (OlairezCount.values (B - q.a)).map (OlairezCount.step i q))).map encode) =
        nextRow i (rows i)
      rw [hnext, ih]
  have hinj : Function.Injective encode := by
    let decode (q : State) : OlairezCount.State n :=
      ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
    have hdecode : Function.LeftInverse decode encode := by
      intro q
      cases q
      rfl
    exact hdecode.injective
  have hcount (l : List (OlairezCount.State n)) (q : OlairezCount.State n) :
      (l.map encode).countP (fun r => decide (r = encode q)) =
        l.countP (fun r => decide (r = q)) := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      by_cases hr : r = q
      · have he : encode r = encode q := congrArg encode hr
        simp [List.countP_cons, hr, he, ih]
      · have he : encode r ≠ encode q := fun h => hr (hinj h)
        simp [List.countP_cons, hr, he, ih]
  have hindices : indices = OlairezCount.terminalIndices n k := rfl
  have hterminal (q : ℤ × ℕ × ℕ) : terminalState q =
      encode (OlairezCount.terminalState n k q) := rfl
  change (∑ q ∈ indices, (rows n).countP (fun r => decide (r = terminalState q))) =
    OlairezCount.terminalSum n k
  rw [hindices]
  unfold OlairezCount.terminalSum
  apply Finset.sum_congr rfl
  intro q hq
  rw [hterminal, ← hrows n]
  simpa only [OlairezCount.D] using
    hcount (OlairezCount.contributions n B n) (OlairezCount.terminalState n k q)

/-- Transport the fixed upstream cardinality theorem to the publication target. -/
theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro n k hn
  obtain ⟨hfinite, hc⟩ := OlairezCount.latticePointCount_terminalSum n k hn
  exact ⟨hfinite, hc.trans (olairezProductCount_eq_terminalSum n k).symm⟩
