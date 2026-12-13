import VerifiedTalmud.Catalog

/-!
# Bekhorot 49a–b and Chullin 137b

Monetary redemption value and the weight of fleece are separate
quantities even where both are expressed in sela.
-/

namespace Talmud.FirstbornDues
open Catalog

/-! ## Bekhorot 49a:12–13, 49b:2–5 -/

inductive Effective
  | now | afterThirty

/-- SOURCE: five sela passed to a priest before the first thirty days
had elapsed. Assume the son reaches the age of redemption. The father
specifies when the payment should take effect. Model only the two
cases of money remaining intact or entirely spent by the due date. -/
def redeemed (p : Person) (whenDue : Effective) (intact : Bool) : Prop :=
  whenDue = .afterThirty ∧ (p = «rav» ∨ (p = «shmuel-(amora)» ∧ intact = true))

theorem advance_dispute (whenDue : Effective) (intact : Bool) :
    (redeemed «rav» whenDue intact ∧ ¬ redeemed «shmuel-(amora)» whenDue intact) ↔
    whenDue = .afterThirty ∧ intact = false := by
  cases whenDue <;> cases intact <;> simp [redeemed,
    show «shmuel-(amora)» ≠ «rav» by decide]

/-- The answers to the two challenges in 49b:3–4 retain the case in
which the money still exists. This restriction matters exactly here. -/
theorem agreement_on_success (whenDue : Effective) (intact : Bool) :
    (redeemed «rav» whenDue intact ∧ redeemed «shmuel-(amora)» whenDue intact) ↔
    whenDue = .afterThirty ∧ intact = true := by
  cases whenDue <;> cases intact <;> simp [redeemed,
    show «shmuel-(amora)» ≠ «rav» by decide]

/-! ## Bekhorot 49b:6–9 -/

/-- DISPUTE: the father already owed his own redemption when he
sold property, before his son's obligation arose. Rabbi Yehuda
allows collection against that value for the father. The Sages
do not. MODELING: extend the two five-sela examples to arbitrary
whole values. Counting recoverable money does not mean tendering
land itself as payment. -/
def both (p : Option Person) (free sold : Nat) : Prop :=
  ∃ fromSale : Nat, fromSale ≤ sold ∧ fromSale ≤ 5 ∧
    (fromSale = 0 ∨ p = some «rabbi-yehudah-b-ilai») ∧
    5 + (5 - fromSale) ≤ free

theorem enough_for_both (free sold : Nat) :
    both (some «rabbi-yehudah-b-ilai») free sold ↔
      5 ≤ free ∧ 10 ≤ free + sold := by
  constructor
  · rintro ⟨n, h, cap, _, paid⟩
    omega
  · rintro ⟨son, sum⟩
    exact ⟨10 - free, by omega, by omega, .inr rfl, by omega⟩

theorem collection_changes_result (free sold : Nat) :
    (both (some «rabbi-yehudah-b-ilai») free sold ∧ ¬ both none free sold) ↔
      5 ≤ free ∧ free < 10 ∧ 10 ≤ free + sold := by
  have sages : both none free sold ↔ 10 ≤ free := by
    constructor
    · rintro ⟨n, _, _, h, spent⟩
      simp at h
      omega
    · exact fun h => ⟨0, Nat.zero_le _, by decide, .inl rfl, h⟩
  rw [enough_for_both, sages]
  omega

theorem only_five :
    ¬ both (some «rabbi-yehudah-b-ilai») 5 0 ∧
    both (some «rabbi-yehudah-b-ilai») 5 5 ∧ ¬ both none 5 5 := by
  exact ⟨fun h => by have := (enough_for_both _ _).mp h; omega,
    (collection_changes_result 5 5).mpr (by decide)⟩

/-! ## Chullin 137b:6–7 and 138a:3 -/

/-- SOURCE: Rav and Shmuel give one sixtieth. For a large gift
distributed to multiple priests, each receives at least five Judean
sela by clean weight. MODELING: input fleece in whole clean sela,
allocations in sixtieths of one sela. The required share therefore
has the same numerical value as the input in the finer unit.
Allocate that exact share, without any voluntary supplement.
Assume an otherwise liable flock. -/
def splitGift (a b : Person) (fleece : Nat) (parts : List Nat) : Prop :=
  a = «rav» ∧ b = «shmuel-(amora)» ∧ 2 ≤ parts.length ∧
    parts.sum = fleece ∧ ∀ x ∈ parts, 300 ≤ x

private theorem floor_sum (parts : List Nat) (floor : ∀ x ∈ parts, 300 ≤ x) :
    300 * parts.length ≤ parts.sum := by
  induction parts with
  | nil => simp
  | cons x xs ih =>
    have hx := floor x (by simp)
    have tail := ih (fun y h => floor y (by simp [h]))
    simp only [List.length_cons, List.sum_cons]
    omega

theorem feasible_split (fleece n : Nat) :
    (∃ parts, splitGift «rav» «shmuel-(amora)» fleece parts ∧ parts.length = n) ↔
      2 ≤ n ∧ 300 * n ≤ fleece := by
  constructor
  · rintro ⟨parts, ⟨_, _, plural, amount, floor⟩, rfl⟩
    exact ⟨plural, amount ▸ floor_sum parts floor⟩
  · rintro ⟨plural, bound⟩
    cases n with
    | zero => omega
    | succ m =>
      let parts := (fleece - 300 * m) :: List.replicate m 300
      have len : parts.length = m + 1 := by simp [parts]
      refine ⟨parts, ⟨rfl, rfl, len ▸ plural, ?_, ?_⟩, len⟩
      · simp [parts]
        omega
      · intro x hx
        simp [parts] at hx
        omega

theorem exact_split (parts : List Nat)
    (h : splitGift «rav» «shmuel-(amora)» (300 * parts.length) parts)
    (x : Nat) (member : x ∈ parts) : x = 300 := by
  obtain ⟨_, _, _, amount, floor⟩ := h
  have low := floor x member
  obtain ⟨left, right, rfl⟩ := List.append_of_mem member
  have a := floor_sum left (fun y h => floor y (by simp [h]))
  have b := floor_sum right (fun y h => floor y (by simp [h]))
  simp at amount
  omega

theorem no_small_split (fleece : Nat) :
    (¬ ∃ parts, splitGift «rav» «shmuel-(amora)» fleece parts) ↔ fleece < 600 := by
  constructor
  · intro no
    apply Nat.lt_of_not_ge
    intro enough
    obtain ⟨parts, ok, _⟩ := (feasible_split fleece 2).mpr ⟨by decide, enough⟩
    exact no ⟨parts, ok⟩
  · rintro small ⟨parts, ok⟩
    have bounds := (feasible_split fleece parts.length).mp ⟨parts, ok, rfl⟩
    omega

/-- SOURCE: Abaye distinguishes Rabbi Yohanan's own view from the
one he transmits in Rabbi Yannai's name. Test the flock's total
weight threshold separately from the amount given per recipient. -/
def sufficientWeight (p : Person) (weight : Nat) : Prop :=
  (p = «rabbi-yannai» ∧ 6 ≤ weight) ∨
  (p = «rabbi-yochanan-b-napacha» ∧ 60 ≤ weight)

theorem reported_thresholds (weight : Nat) :
    (sufficientWeight «rabbi-yannai» weight ∧
      ¬ sufficientWeight «rabbi-yochanan-b-napacha» weight) ↔
      6 ≤ weight ∧ weight < 60 := by
  have diff : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [sufficientWeight, diff, Ne.symm diff]

end Talmud.FirstbornDues
