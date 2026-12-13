import VerifiedTalmud.Catalog

namespace Talmud.Measures
open Catalog

/- SOURCE: Chullin 138a:10–13. Five eligible sheep, all the fleeces
retained, all other thresholds met. Rav Hisda looks at ownership at
shearing. Natan bar Hoshaya requires retention through completion.
MODELING: each animal belongs to the shearer from tick zero up to,
but excluding, its transfer tick. No reacquisition. -/
abbrev Times := Fin 5 → Nat

def completes (sheared : Times) (last : Nat) : Prop :=
  (∀ i, sheared i ≤ last) ∧ ∃ i, sheared i = last

def owes (speaker : Person) (sheared transfer : Times) (last : Nat) : Prop :=
  (speaker = «rav-chisda» ∧ ∀ i, sheared i < transfer i) ∨
  (speaker = «rebbi-nathan-b-hoshaiah» ∧ ∀ i, last < transfer i)

private theorem speakers : «rav-chisda» ≠ «rebbi-nathan-b-hoshaiah» := by decide

theorem retained (sheared transfer : Times) (last : Nat) (h : completes sheared last)
    (n : owes «rebbi-nathan-b-hoshaiah» sheared transfer last) :
    owes «rav-chisda» sheared transfer last := by
  simp [owes, Ne.symm speakers] at n
  exact .inl ⟨rfl, fun i => Nat.lt_of_le_of_lt (h.1 i) (n i)⟩

theorem sale_dispute (sheared transfer : Times) (last : Nat) :
    (owes «rav-chisda» sheared transfer last ∧
      ¬ owes «rebbi-nathan-b-hoshaiah» sheared transfer last) ↔
    (∀ i, sheared i < transfer i) ∧ ∃ i, transfer i ≤ last := by
  simp [owes, speakers, Ne.symm speakers]

theorem immediate_sales (sheared : Times) (last : Nat) (h : completes sheared last) :
    let sold := fun i => sheared i + 1
    owes «rav-chisda» sheared sold last ∧
      (owes «rebbi-nathan-b-hoshaiah» sheared sold last ↔ ∀ i, sheared i = last) := by
  simp [owes, speakers, Ne.symm speakers]
  constructor
  · intro k i
    have := h.1 i
    have := k i
    omega
  · intro k i
    rw [k i]
    omega

theorem five_in_order :
    owes «rav-chisda» (fun i => i.val) (fun i => i.val + 1) 4 ∧
    ¬ owes «rebbi-nathan-b-hoshaiah» (fun i => i.val) (fun i => i.val + 1) 4 :=
  (sale_dispute ..).mpr ⟨fun _ => Nat.lt_succ_self _, 0, by decide⟩

/-- With a common transfer date, both tests reduce to the last shearing. -/
theorem fixed_term (sheared : Times) (last stop : Nat) (h : completes sheared last) :
    (owes «rav-chisda» sheared (fun _ => stop) last ↔ last < stop) ∧
    (owes «rebbi-nathan-b-hoshaiah» sheared (fun _ => stop) last ↔ last < stop) := by
  obtain ⟨i, hi⟩ := h.2
  unfold owes
  constructor
  · constructor
    · rintro (⟨_, k⟩ | ⟨bad, _⟩)
      · exact hi ▸ k i
      · contradiction
    · exact fun k => .inl ⟨rfl, fun j => Nat.lt_of_le_of_lt (h.1 j) k⟩
  · simp [Ne.symm speakers]

theorem thirty_days (sheared : Times) (last : Nat)
    (h : completes sheared last) (within : last < 30) :
    owes «rav-chisda» sheared (fun _ => 30) last ∧
    owes «rebbi-nathan-b-hoshaiah» sheared (fun _ => 30) last :=
  ⟨(fixed_term _ _ 30 h).1.mpr within, (fixed_term _ _ 30 h).2.mpr within⟩

/- SOURCE: Keritot 13a:3–6,10. Ravnai reports Shmuel and Rav Pappa
explains the local test. The Gemara refutes that report for impure
food by a baraita timing the complete quantity from start to finish.
MODELING: hold the aggregate food quantity fixed at half a peras.
Use a list of times per olive-bulk and the total intervening pause.
No numerical conversion between volume measures is assumed. -/
def proposed (authority reporter interpreter : Person) (limit : Nat) (parts : List Nat) : Prop :=
  authority = «shmuel-(amora)» ∧ reporter = ravnai ∧ interpreter = «rav-pappa» ∧ ∀ t ∈ parts, t ≤ limit

def combined (limit pause : Nat) (parts : List Nat) : Prop :=
  parts.sum + pause ≤ limit

private theorem bounded_part (t : Nat) (parts : List Nat) (ht : t ∈ parts) :
    t ≤ parts.sum := by
  induction parts with
  | nil => simp at ht
  | cons x xs ih =>
    simp only [List.mem_cons] at ht
    simp only [List.sum_cons]
    rcases ht with rfl | h
    · omega
    · have := ih h
      omega

theorem global_implies_local (limit pause : Nat) (parts : List Nat)
    (h : combined limit pause parts) :
    proposed «shmuel-(amora)» ravnai «rav-pappa» limit parts := by
  unfold combined at h
  refine ⟨rfl, rfl, rfl, fun t ht => ?_⟩
  have := bounded_part t parts ht
  omega

theorem pause_boundary (limit pause : Nat) (parts : List Nat) :
    combined limit pause parts ↔
    parts.sum ≤ limit ∧ pause ≤ limit - parts.sum := by
  unfold combined
  omega

theorem one_tick_too_long (limit x y : Nat) (rest : List Nat)
    (fits : (x :: y :: rest).sum ≤ limit) :
    let parts := x :: y :: rest
    proposed «shmuel-(amora)» ravnai «rav-pappa» limit parts ∧
    combined limit (limit - parts.sum) parts ∧
    ¬ combined limit (limit - parts.sum + 1) parts := by
  intro parts
  have h := (pause_boundary limit (limit-parts.sum) parts).mpr ⟨fits, by omega⟩
  exact ⟨global_implies_local _ _ _ h, h, by rw [pause_boundary]; omega⟩

theorem no_pause_counterexample (limit : Nat) (h : 0 < limit) (rest : List Nat)
    (hr : ∀ t ∈ rest, t ≤ limit) :
    proposed «shmuel-(amora)» ravnai «rav-pappa» limit (limit :: 1 :: rest) ∧
    ¬ combined limit 0 (limit :: 1 :: rest) := by
  constructor
  · refine ⟨rfl, rfl, rfl, fun t ht => ?_⟩
    simp only [List.mem_cons] at ht
    rcases ht with rfl | rfl | ht
    · omega
    · omega
    · exact hr t ht
  · simp [combined]
    omega

/- SOURCE: Keritot 13a:7,11–12. Rav Yehuda explains that immersion
between two subthreshold amounts does not reset the accounting. -/
def afterDip (speaker : Person) (amount x y limit elapsed : Nat) : Prop :=
  speaker = «rav-yehudah-b-yechezkel» ∧ x < amount ∧ y < amount ∧
    amount ≤ x + y ∧ elapsed ≤ limit

theorem completion_after_dip (amount x y limit elapsed : Nat)
    (hx : x < amount) (hy : y < amount) :
    afterDip «rav-yehudah-b-yechezkel» amount x y limit elapsed ↔
    amount - x ≤ y ∧ elapsed ≤ limit := by
  simp [afterDip, hx, hy]
  omega

theorem reset_fails (amount x limit : Nat) (positive : 0 < x) (below : x < amount) :
    afterDip «rav-yehudah-b-yechezkel» amount x (amount-x) limit limit ∧
    amount - x < amount ∧
    ¬ afterDip «rav-yehudah-b-yechezkel» amount x (amount-x) limit (limit+1) := by
  simp [afterDip]
  omega

end Talmud.Measures
