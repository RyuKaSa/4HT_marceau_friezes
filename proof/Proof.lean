/-
  Marceau's conjecture on friezes (J.-F. Marceau, "Pavages additifs", arXiv:1205.5213, 2012).

  READ ONLY TWO PARTS.
  1. INPUT:  the definitions directly below, up to `def Statement`.
  2. OUTPUT: the final theorems at the end of the file, and the lines that Lean prints:
       'marceau' depends on axioms: [propext, Classical.choice, Quot.sound]
     These are standard axioms of Lean. The word `sorryAx` would mean "not proved".

  Check:  lean Proof.lean      (core Lean 4 only, no Mathlib; a few seconds)
-/

/-- A pavage (frieze pattern) with `n` lines. `F r i` is the number at place `i` of line `r`.
Line 1 and line `n` contain only 1. All numbers are positive integers. Four neighbours
        a
      b   c          with  a = F (r-1) (i+1),  b = F r i,  c = F r (i+1),  d = F (r+1) i
        d
satisfy the rule  b * c - a * d = 1. -/
structure Pavage (n : Nat) (F : Nat → Int → Int) : Prop where
  first : ∀ i, F 1 i = 1
  last  : ∀ i, F n i = 1
  pos   : ∀ r i, 1 ≤ r → r ≤ n → 0 < F r i
  rule  : ∀ r i, 1 < r → r < n → F r i * F r (i+1) = F (r-1) (i+1) * F (r+1) i + 1

/-- A pavage with infinitely many lines: line 1 contains only 1, all numbers are positive integers,
the same rule holds, and no other line contains only 1. -/
structure InfinitePavage (G : Nat → Int → Int) : Prop where
  first : ∀ i, G 1 i = 1
  pos   : ∀ r i, 1 ≤ r → 0 < G r i
  rule  : ∀ r i, 1 < r → G r i * G r (i+1) = G (r-1) (i+1) * G (r+1) i + 1
  open_ : ∀ r, 1 < r → ∃ i, G r i ≠ 1

/-- Marceau's conjecture: take a pavage with `n` lines, and a line `k` that is not the first, the second,
the last or the second-to-last line (`3 ≤ k ≤ n - 2`). Put it below a line of 1s, and continue
with the rule. The result is an infinite pavage (and it is the only one with this second line). -/
def Statement : Prop :=
  ∀ (n : Nat) (F : Nat → Int → Int) (k : Nat), Pavage n F → 3 ≤ k → k + 2 ≤ n →
    ∃ G, InfinitePavage G ∧ (∀ i, G 2 i = F k i) ∧
      ∀ G', InfinitePavage G' → (∀ i, G' 2 i = F k i) → ∀ r i, 1 ≤ r → G' r i = G r i

/-- Test of the definition: the pavage with 5 lines `1 | 1 3 1 3 … | 2 2 2 … | 1 3 1 3 … | 1`.
Its line 3 is `2 2 2 …`; below a line of 1s it gives the infinite pavage `1 | 2 | 3 | 4 | …`. -/
example : Pavage 5 (fun r i => if r = 3 then 2 else if r = 2 ∨ r = 4 then (if i % 2 = 0 then 1 else 3) else 1) where
  first _ := rfl
  last _ := rfl
  pos r i _ _ := by repeat' split
                    all_goals omega
  rule r i h1 h2 := by
    rcases (by omega : r = 2 ∨ r = 3 ∨ r = 4) with h | h | h <;> subst h <;>
      rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with h | h <;>
      simp [h, show (i+1) % 2 = 1 - i % 2 by omega]
example : InfinitePavage (fun r _ => (r : Int)) where
  first _ := rfl
  pos r _ h := Int.ofNat_lt.mpr h
  rule r _ h := by
    obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩
    simp only [Nat.add_sub_cancel]; grind
  open_ r h := ⟨0, by omega⟩

/-! ## The proof (no need to read it: Lean checks it) -/

/-- the weight of a place, from the number `m` at this place and its two neighbours -/
def wt (l m r : Int) : Int :=
  if m = 1 then (if l = 2 ∨ r = 2 then 3 else 2) else if m = 2 ∧ (l = 1 ∨ r = 1) then 2 else 1

/-- the local facts about three consecutive numbers of the line -/
structure Local (x : Int → Int) : Prop where
  pos : ∀ i, 0 < x i
  A : ∀ i, x i = 1 → x (i+1) = 1 → False
  B : ∀ i, x i = 1 → x (i+1+1) = 1 → False
  C : ∀ i, x (i+1) = 1 → x (i+1+1) = 2 → 5 ≤ x i
  C' : ∀ i, x (i+1) = 1 → x i = 2 → 5 ≤ x (i+1+1)
  D : ∀ i, x i = 1 → x (i+1) = 2 → 5 ≤ x (i+1+1)
  D' : ∀ i, x (i+1+1) = 1 → x (i+1) = 2 → 5 ≤ x i

theorem wt_pos (l m r : Int) : 0 < wt l m r := by unfold wt; split <;> split <;> omega

theorem wt_one {l m r : Int} (h1 : m ≠ 1) (h2 : ¬ (m = 2 ∧ (l = 1 ∨ r = 1))) : wt l m r = 1 := by
  unfold wt; rw [if_neg h1, if_neg h2]
theorem wt_le3 (l m r : Int) : wt l m r ≤ 3 := by unfold wt; split <;> split <;> omega
theorem wt_le2 {l m r : Int} (h1 : m ≠ 1) : wt l m r ≤ 2 := by unfold wt; rw [if_neg h1]; split <;> omega
theorem wt_two {l m r : Int} (h : 1 < wt l m r) : m = 1 ∨ (m = 2 ∧ (l = 1 ∨ r = 1)) := by
  refine Classical.byContradiction (fun hn => ?_)
  have := wt_one (l := l) (m := m) (r := r) (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)); omega
theorem wt_three {l m r : Int} (h : 2 < wt l m r) : m = 1 ∧ (l = 2 ∨ r = 2) := by
  by_cases h1 : m = 1
  · refine ⟨h1, Classical.byContradiction (fun hn => ?_)⟩
    unfold wt at h; rw [if_pos h1, if_neg hn] at h; omega
  · have := wt_le2 (l := l) (r := r) h1; omega

theorem wt_ineq {x : Int → Int} (h : Local x) (i : Int) :
    wt (x i) (x (i+1)) (x (i+1+1)) + wt (x (i+1+1)) (x (i+1+1+1)) (x (i+1+1+1+1))
      ≤ x (i+1+1) * wt (x (i+1)) (x (i+1+1)) (x (i+1+1+1)) := by
  have p2 := h.pos (i+1+1)
  have a1 := h.A (i+1); have a2 := h.A (i+1+1)
  have b1 := h.B (i+1)
  have c0 := h.C i; have c2 := h.C (i+1+1)
  have c0' := h.C' i; have c1 := h.C (i+1); have c1' := h.C' (i+1); have c2' := h.C' (i+1+1)
  have d0 := h.D i; have d1 := h.D (i+1)
  have d1' := h.D' (i+1); have d2' := h.D' (i+1+1)
  generalize x i = a at *
  generalize x (i+1) = b at *
  generalize x (i+1+1) = c at *
  generalize x (i+1+1+1) = d at *
  generalize x (i+1+1+1+1) = e at *
  have ub := wt_le3 a b c; have ud := wt_le3 c d e
  rcases (by omega : c = 1 ∨ c = 2 ∨ 3 ≤ c) with hc | hc | hc
  · subst hc
    have hc : (1:Int) = 1 := rfl
    have hb1 : b ≠ 1 := fun h => a1 h hc
    have hd1 : d ≠ 1 := fun h => a2 hc h
    have vb := wt_le2 (l := a) (r := 1) hb1; have vd := wt_le2 (l := 1) (r := e) hd1
    by_cases hb : b = 2
    · have hd := c1' hc hb
      have hY : wt b 1 d = 3 := by unfold wt; rw [if_pos hc, if_pos (Or.inl hb)]
      have hZ := wt_one (l := 1) (m := d) (r := e) hd1 (by omega)
      rw [hY, hZ]; omega
    · have hX := wt_one (l := a) (m := b) (r := 1) hb1 (by omega)
      by_cases hd : d = 2
      · have hY : wt b 1 d = 3 := by unfold wt; rw [if_pos hc, if_pos (Or.inr hd)]
        rw [hY, hX]; omega
      · have hY : wt b 1 d = 2 := by unfold wt; rw [if_pos hc, if_neg (by omega)]
        have hZ := wt_one (l := 1) (m := d) (r := e) hd1 (by omega)
        rw [hY, hX, hZ]; omega
  · subst hc
    have hc : (2:Int) = 2 := rfl
    by_cases hb : b = 1
    · have hd := d1 hb hc
      have hY : wt b 2 d = 2 := by unfold wt; rw [if_neg (by omega), if_pos ⟨hc, Or.inl hb⟩]
      have hZ := wt_one (l := 2) (m := d) (r := e) (by omega) (by omega)
      rw [hY, hZ]; omega
    · by_cases hd : d = 1
      · have hb5 := d1' hd hc
        have hY : wt b 2 d = 2 := by unfold wt; rw [if_neg (by omega), if_pos ⟨hc, Or.inr hd⟩]
        have hX := wt_one (l := a) (m := b) (r := 2) (by omega) (by omega)
        rw [hY, hX]; omega
      · have hY := wt_one (l := b) (m := 2) (r := d) (by omega) (by omega)
        have hX := wt_one (l := a) (m := b) (r := 2) hb (by
          rintro ⟨h1, h2 | h2⟩
          · have := d0 h2 h1; omega
          · omega)
        have hZ := wt_one (l := 2) (m := d) (r := e) hd (by
          rintro ⟨h1, h2 | h2⟩
          · omega
          · have := d2' h2 h1; omega)
        rw [hY, hX, hZ]; omega
  · have hY := wt_one (l := b) (m := c) (r := d) (by omega) (by omega)
    have X3 : 2 < wt a b c → b = 1 ∧ 5 ≤ c := by
      intro h; have ⟨h1, h2⟩ := wt_three h
      rcases h2 with h2 | h2
      · exact ⟨h1, c0' h1 h2⟩
      · omega
    have Z3 : 2 < wt c d e → d = 1 ∧ 5 ≤ c := by
      intro h; have ⟨h1, h2⟩ := wt_three h
      rcases h2 with h2 | h2
      · omega
      · exact ⟨h1, c2 h1 h2⟩
    have X2 : 1 < wt a b c → b = 1 ∨ 5 ≤ c := by
      intro h; rcases wt_two h with h1 | ⟨h1, h2 | h2⟩
      · exact Or.inl h1
      · exact Or.inr (d0 h2 h1)
      · omega
    have Z2 : 1 < wt c d e → d = 1 ∨ 5 ≤ c := by
      intro h; rcases wt_two h with h1 | ⟨h1, h2 | h2⟩
      · exact Or.inl h1
      · omega
      · exact Or.inr (d2' h2 h1)
    have nb : b = 1 → d ≠ 1 := fun h h' => b1 h h'
    rw [hY, Int.mul_one]
    generalize wt a b c = X at *
    generalize wt c d e = Z at *
    by_cases h5 : 5 ≤ c
    · by_cases hb : b = 1
      · have := nb hb
        have : ¬ 2 < Z := fun h => this (Z3 h).1
        omega
      · have : ¬ 2 < X := fun h => hb (X3 h).1
        omega
    · have k1 : ¬ 2 < X := fun h => h5 (X3 h).2
      have k2 : ¬ 2 < Z := fun h => h5 (Z3 h).2
      by_cases hb : b = 1
      · have k3 : ¬ 1 < Z := fun h => (Z2 h).elim (nb hb) h5
        omega
      · have k3 : ¬ 1 < X := fun h => (X2 h).elim hb h5
        omega

/-- five consecutive positive lines with the rule give the local facts for the middle line -/
theorem local_of_rows {u p x q w : Int → Int} (hu : ∀ i, 0 < u i) (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 < x i)
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (R : ∀ i, x i * x (i+1) = p (i+1) * q i + 1) (Rp : ∀ i, p i * p (i+1) = u (i+1) * x i + 1)
    (Rq : ∀ i, q i * q (i+1) = x (i+1) * w i + 1) : Local x := by
  have one : ∀ a b : Int, 0 < a → 0 < b → a * b = 1 → a = 1 ∧ b = 1 := by
    intro a b ha hb h
    have h1 := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega)
    have h2 : (a-1)*(b-1) = a*b-a-b+1 := by grind
    omega
  have big : ∀ a b : Int, ∀ m n : Int, 0 ≤ m → m ≤ a → 0 ≤ n → n ≤ b → m*n ≤ a*b := by
    intro a b m n hm ha hn hb; exact Int.mul_le_mul ha hb hn (by omega)
  refine ⟨hx, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1 h2
    have := R i; rw [h1, h2] at this
    have := Int.mul_pos (hp (i+1)) (hq i); omega
  · intro i h1 h2
    have r1 := R i; have r2 := R (i+1); have rp := Rp (i+1); have rq := Rq i
    rw [h1] at r1; rw [h2] at r2
    have hA := Int.mul_pos (hu (i+1+1)) (hx (i+1)); have hB := Int.mul_pos (hx (i+1)) (hw i)
    have k1 := big (u (i+1+1)) (x (i+1)) 1 (x (i+1)) (by omega) (by have := hu (i+1+1); omega) (by have := hx (i+1); omega) (by omega)
    have k2 := big (x (i+1)) (w i) (x (i+1)) 1 (by have := hx (i+1); omega) (by omega) (by omega) (by have := hw i; omega)
    have hx1 := hx (i+1)
    have key : (p (i+1) * p (i+1+1)) * (q i * q (i+1)) = (p (i+1) * q i) * (p (i+1+1) * q (i+1)) := by grind
    have e1 : p (i+1) * q i = x (i+1) - 1 := by omega
    have e2 : p (i+1+1) * q (i+1) = x (i+1) - 1 := by omega
    rw [e1, e2] at key
    have k3 := big (p (i+1) * p (i+1+1)) (q i * q (i+1)) (x (i+1)+1) (x (i+1)+1) (by omega) (by omega) (by omega) (by omega)
    have k4 : (x (i+1)+1)*(x (i+1)+1) = (x (i+1)-1)*(x (i+1)-1) + 4*x (i+1) := by grind
    omega
  · intro i h1 h2          -- x(i+1)=1, x(i+2)=2 → x(i) ≥ 5
    have r := R (i+1); rw [h1, h2] at r
    have ⟨e1, e2⟩ := one _ _ (hp (i+1+1)) (hq (i+1)) (by omega)
    have r0 := R i; have rp := Rp (i+1); have rq := Rq i
    rw [h1] at r0 rp rq; rw [e1] at rp; rw [e2] at rq
    have := hu (i+1+1); have := hw i
    have := big (p (i+1)) (q i) 2 2 (by omega) (by omega) (by omega) (by omega)
    omega
  · intro i h1 h2          -- x(i+1)=1, x(i)=2 → x(i+2) ≥ 5
    have r := R i; rw [h1, h2] at r
    have ⟨e1, e2⟩ := one _ _ (hp (i+1)) (hq i) (by omega)
    have r0 := R (i+1); have rp := Rp (i+1); have rq := Rq i
    rw [h1] at r0 rp rq; rw [e1] at rp; rw [e2] at rq
    have := hu (i+1+1); have := hw i
    have := big (p (i+1+1)) (q (i+1)) 2 2 (by omega) (by omega) (by omega) (by omega)
    omega
  · intro i h1 h2          -- x(i)=1, x(i+1)=2 → x(i+2) ≥ 5
    have r := R i; rw [h1, h2] at r
    have ⟨e1, e2⟩ := one _ _ (hp (i+1)) (hq i) (by omega)
    have r0 := R (i+1); have rp := Rp (i+1); have rq := Rq i
    rw [h2] at r0 rp rq; rw [e1] at rp; rw [e2] at rq
    have := hu (i+1+1); have := hw i
    have := big (p (i+1+1)) (q (i+1)) 3 3 (by omega) (by omega) (by omega) (by omega)
    omega
  · intro i h1 h2          -- x(i+2)=1, x(i+1)=2 → x(i) ≥ 5
    have r := R (i+1); rw [h1, h2] at r
    have ⟨e1, e2⟩ := one _ _ (hp (i+1+1)) (hq (i+1)) (by omega)
    have r0 := R i; have rp := Rp (i+1); have rq := Rq i
    rw [h2] at r0 rp rq; rw [e1] at rp; rw [e2] at rq
    have := hu (i+1+1); have := hw i
    have := big (p (i+1)) (q i) 3 3 (by omega) (by omega) (by omega) (by omega)
    omega

/-- the array with lines 0, 1, x, … : each line from the two lines above -/
def build (x : Int → Int) : Nat → Int → Int
  | 0, _ => 0
  | 1, _ => 1
  | r+2, i => x (i + r) * build x (r+1) i - build x r i

theorem build_rule (x : Int → Int) : ∀ (r : Nat) (i : Int),
    build x (r+1) i * build x (r+1) (i+1) = build x r (i+1) * build x (r+2) i + 1 := by
  intro r
  induction r with
  | zero => intro i; simp [build]
  | succ r ih =>
    intro i
    have h := ih i
    have e1 : build x (r+3) i = x (i+(r+1:Nat)) * build x (r+2) i - build x (r+1) i := rfl
    have e2 : build x (r+2) (i+1) = x (i+1+(r:Nat)) * build x (r+1) (i+1) - build x r (i+1) := rfl
    have e3 : i+1+(r:Nat) = i+(r+1:Nat) := by omega
    rw [e3] at e2
    rw [show r+1+1 = r+2 from rfl, show r+1+2 = r+3 from rfl, e1, e2]
    generalize x (i+(r+1:Nat)) = c at *
    generalize build x (r+2) i = A at *
    generalize build x (r+1) i = B at *
    generalize build x (r+1) (i+1) = C at *
    generalize build x r (i+1) = E at *
    grind

/-- weights `V` with `V(i) + V(i+2) ≤ x(i+1) V(i+1)` make all lines positive -/
theorem build_pos (x V : Int → Int) (hV : ∀ i, 0 < V i) (h : ∀ i, V i + V (i+1+1) ≤ x (i+1) * V (i+1)) :
    ∀ (r : Nat) (i : Int), 0 ≤ build x r i ∧ 0 < build x (r+1) i ∧
      0 < build x (r+1) i * V (i-1+r) - build x r i * V (i+r) := by
  intro r i
  induction r with
  | zero => have := hV (i-1+(0:Nat)); refine ⟨by simp [build], by simp [build], ?_⟩; simp only [build]; omega
  | succ r ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : build x (r+2) i = x (i+r) * build x (r+1) i - build x r i := rfl
    have hv := h (i-1+r)
    have a1 : i-1+(r:Int)+1 = i+r := by omega
    have a2 : i+(r:Int)+1 = i+((r+1:Nat):Int) := by omega
    have a3 : i-1+((r+1:Nat):Int) = i+r := by omega
    rw [a1, a2] at hv
    have m := Int.mul_le_mul_of_nonneg_left hv (Int.le_of_lt h2)
    have key : 0 < build x (r+2) i * V (i-1+((r+1:Nat):Int)) - build x (r+1) i * V (i+((r+1:Nat):Int)) := by
      rw [a3, e1]
      generalize build x (r+1) i = B at *
      generalize build x r i = E at *
      generalize V (i+((r+1:Nat):Int)) = V2 at *
      generalize V (i+r) = V1 at *
      generalize V (i-1+r) = V0 at *
      generalize x (i+r) = c at *
      grind
    refine ⟨Int.le_of_lt h2, ?_, key⟩
    have v1 := hV (i+((r+1:Nat):Int)); have v2 := hV (i-1+((r+1:Nat):Int))
    have := Int.mul_pos h2 v1
    exact Int.pos_of_mul_pos_left (by omega : 0 < build x (r+2) i * V (i-1+((r+1:Nat):Int))) v2

/-- the theorem for five consecutive positive lines of any array with the rule -/
theorem five_lines {u p x q w : Int → Int} (hu : ∀ i, 0 < u i) (hp : ∀ i, 0 < p i) (hx : ∀ i, 0 < x i)
    (hq : ∀ i, 0 < q i) (hw : ∀ i, 0 < w i)
    (R : ∀ i, x i * x (i+1) = p (i+1) * q i + 1) (Rp : ∀ i, p i * p (i+1) = u (i+1) * x i + 1)
    (Rq : ∀ i, q i * q (i+1) = x (i+1) * w i + 1) :
    ∃ G, InfinitePavage G ∧ (∀ i, G 2 i = x i) ∧
      ∀ G', InfinitePavage G' → (∀ i, G' 2 i = x i) → ∀ r i, 1 ≤ r → G' r i = G r i := by
  have hl := local_of_rows hu hp hx hq hw R Rp Rq
  have hP := build_pos x (fun i => wt (x (i-1)) (x i) (x (i+1))) (fun i => wt_pos _ _ _) (by
    intro i
    have := wt_ineq hl (i-1)
    rw [show i-1+1 = i by omega] at this
    simp only [show i+1+1-1 = i+1 by omega, show i+1-1 = i by omega]
    exact this)
  have pos : ∀ r i, 1 ≤ r → 0 < build x r i := by
    intro r i hr; obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩; exact (hP s i).2.1
  have rule : ∀ r i, 1 < r → build x r i * build x r (i+1) = build x (r-1) (i+1) * build x (r+1) i + 1 := by
    intro r i hr; obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩; exact build_rule x s i
  refine ⟨build x, ⟨fun i => rfl, pos, rule, ?_⟩, fun i => by simp [build], ?_⟩
  · intro r hr
    refine Classical.byContradiction (fun hne => ?_)
    have h1 : ∀ i, build x r i = 1 := fun i => Classical.byContradiction (fun h => hne ⟨i, h⟩)
    have := rule r 0 hr; rw [h1, h1] at this
    have := Int.mul_pos (pos (r-1) (0+1) (by omega)) (pos (r+1) 0 (by omega)); omega
  · intro G' hG h2
    have step : ∀ r : Nat, (∀ i, G' (r+1) i = build x (r+1) i) ∧ (∀ i, G' (r+2) i = build x (r+2) i) := by
      intro r
      induction r with
      | zero => exact ⟨fun i => hG.first i, fun i => by rw [h2 i]; simp [build]⟩
      | succ r ih =>
        refine ⟨ih.2, fun i => ?_⟩
        have e1 := hG.rule (r+2) i (by omega)
        have e2 := rule (r+2) i (by omega)
        simp only [show r+2-1 = r+1 from rfl, show r+2+1 = r+3 from rfl] at e1 e2
        rw [ih.2 i, ih.2 (i+1), ih.1 (i+1), e2] at e1
        have hp := pos (r+1) (i+1) (by omega)
        have : build x (r+1) (i+1) * build x (r+3) i = build x (r+1) (i+1) * G' (r+3) i := by omega
        exact (Int.eq_of_mul_eq_mul_left (by omega) this).symm
    intro r i hr; obtain ⟨s, rfl⟩ : ∃ s, r = s+1 := ⟨r-1, by omega⟩; exact (step s).1 i

/-! ## Final theorems -/

/-- **Marceau's conjecture is true.** -/
theorem marceau : Statement := by
  intro n F k h h3 hn
  obtain ⟨m, rfl⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
  exact five_lines (u := F (m+1)) (p := F (m+2)) (x := F (m+3)) (q := F (m+4)) (w := F (m+5))
    (fun i => h.pos _ i (by omega) (by omega)) (fun i => h.pos _ i (by omega) (by omega)) (fun i => h.pos _ i (by omega) (by omega))
    (fun i => h.pos _ i (by omega) (by omega)) (fun i => h.pos _ i (by omega) (by omega))
    (fun i => h.rule (m+3) i (by omega) (by omega)) (fun i => h.rule (m+2) i (by omega) (by omega)) (fun i => h.rule (m+4) i (by omega) (by omega))

/-- The same is true for an infinite pavage: each line `k ≥ 3` gives a new infinite pavage. -/
theorem marceau_infinite (F : Nat → Int → Int) (k : Nat) (h : InfinitePavage F) (h3 : 3 ≤ k) :
    ∃ G, InfinitePavage G ∧ ∀ i, G 2 i = F k i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
  obtain ⟨G, h1, h2, _⟩ := five_lines (u := F (m+1)) (p := F (m+2)) (x := F (m+3)) (q := F (m+4)) (w := F (m+5))
    (fun i => h.pos _ i (by omega)) (fun i => h.pos _ i (by omega)) (fun i => h.pos _ i (by omega))
    (fun i => h.pos _ i (by omega)) (fun i => h.pos _ i (by omega))
    (fun i => h.rule (m+3) i (by omega)) (fun i => h.rule (m+2) i (by omega)) (fun i => h.rule (m+4) i (by omega))
  exact ⟨G, h1, h2⟩

#print axioms marceau
#print axioms marceau_infinite
