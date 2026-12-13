import VerifiedTalmud.Catalog

/-!
# Jerusalem Talmud Demai 7:7–8

MODELING: uncertainty about kind, quantity or location yields different
questions. Distinguish an effective designation, a required form of
words, and geometric coverage of candidate rows of jars.
-/

namespace Talmud.DemaiAccounts
open Catalog
set_option autoImplicit false

/-- SOURCE: 7:7:2. Reish Lakish states both positive alternatives.
Rabbi Yonah requires an explicit negative clause, Rabbi Yoḥanan does
not. Hold the positive clauses fixed. -/
def form (sage : Person) (negative : Bool) : Prop :=
  (sage = «rabbi-yonah» ∧ negative = true) ∨ sage = «rabbi-yochanan-b-napacha»

theorem common_wording (negative : Bool) :
    (form «rabbi-yonah» negative ∧ form «rabbi-yochanan-b-napacha» negative) ↔
      negative = true := by
  simp [form, «rabbi-yonah», «rabbi-yochanan-b-napacha»]

/-- SOURCE: 7:7:3. Fix the case with no outside supply. The
one-in-101 procedure requires a kind for which lifting is possible.
Distinguish nuts already cracked from deliberately cracking them. -/
def lifting (sage : Person) (cracked : Bool) (all sacred : Nat) : Prop :=
  sage = «rabbi-elazar-b-arakh» ∧ cracked = true ∧ 101*sacred ≤ all

def afterQuestion (asker responder : Person) (already : Bool) (all sacred : Nat) : Prop :=
  asker = «rebbi-hillel-b-pazi» ∧ responder = «rabbi-yonah» ∧
  ∃ crackNow : Bool, crackNow = false ∧
    lifting «rabbi-elazar-b-arakh» (already || crackNow) all sacred

theorem ratio_not_enough (all sacred : Nat) (h : 101*sacred ≤ all) :
    afterQuestion «rebbi-hillel-b-pazi» «rabbi-yonah» true all sacred ∧
    ¬ afterQuestion «rebbi-hillel-b-pazi» «rabbi-yonah» false all sacred := by
  simp [afterQuestion,lifting,h]

theorem threshold_for_cracked (other sacred : Nat) :
    afterQuestion «rebbi-hillel-b-pazi» «rabbi-yonah» true (other+sacred) sacred ↔
    100*sacred ≤ other := by
  simp [afterQuestion,lifting]
  omega

/-- SOURCE: 7:7:5–6. The two named authorities are not assigned to
the two alternatives. Code the distinction by whether the entire
amount is designated as second tithe in the second approach. -/
def alternatives (reporter : Person) (allSecond : Person → Bool) : Prop :=
  reporter = «rabbi-abahu» ∧ allSecond «rabi» ≠ allSecond «rabbi-dostai-b-r-yannai»

theorem names_underdetermined (choice : Bool) :
    ∃ f, alternatives «rabbi-abahu» f ∧ f «rabi» = choice ∧
      f «rabbi-dostai-b-r-yannai» = !choice := by
  refine ⟨fun p => if p = «rabi» then choice else !choice, ?_⟩
  cases choice <;> simp [alternatives, «rabi», «rabbi-dostai-b-r-yannai»]

/-- MODELING: fix 100 units of tevel. Interpolate only under the
hypothesis that the amount removed, in hundredths, has the form
base + rate * tithe. The text supplies 82.8 and 91.9. -/
def fitsExamples (base rate : Nat) : Prop :=
  base + 80*rate = 8280 ∧ base + 90*rate = 9190

theorem unique_linear_fit (base rate : Nat) :
    fitsExamples base rate ↔ base = 1000 ∧ rate = 91 := by
  unfold fitsExamples
  omega

theorem meets_equal_case (base rate : Nat) (h : fitsExamples base rate) :
    base + 100*rate = 10100 ∧
      80*9190 ≠ 90*8280 := by
  obtain ⟨rfl,rfl⟩ := (unique_linear_fit base rate).mp h
  constructor
  · rfl
  · decide

/-- SOURCE: 7:8:1. MODELING: rows and columns are indexed from zero.
For an even square a half-row is the first or last half. Coverage
means meeting every candidate segment, not determining the tithe. -/
def diagonals (half row col : Nat) : Prop :=
  row = col ∨ row + col + 1 = 2*half

theorem halves_covered (half row : Nat) (valid : row < 2*half) :
    ∃ a b, a < half ∧ half ≤ b ∧ b < 2*half ∧
      ∀ col, diagonals half row col ↔ col = a ∨ col = b := by
  by_cases h : row < half
  · refine ⟨row, 2*half-1-row, h, by omega, by omega, ?_⟩
    intro col
    unfold diagonals
    omega
  · refine ⟨2*half-1-row, row, by omega, by omega, valid, ?_⟩
    intro col
    unfold diagonals
    omega

theorem every_selected_jar_needed (half row col : Nat) (valid : row < 2*half)
    (chosen : diagonals half row col) :
    ¬ ∃ other, other ≠ col ∧ diagonals half row other ∧
      (other < half ↔ col < half) := by
  obtain ⟨a,b,ha,hb,_,cover⟩ := halves_covered half row valid
  rintro ⟨other,ne,otherChosen,same⟩
  rw [cover] at chosen otherChosen
  omega

/-- SOURCE: 7:8:3. Follow the closing attribution in Hebrew. The
first and last places are complementary in the two-vessel case. -/
def concern (interpreter sage : Person) (firstImpure : Bool) : Prop :=
  interpreter = «rebbi-yose-b-rebbu-abun» ∧
  ((sage = «rabi» ∧ firstImpure = true) ∨
    (sage = «rabbi-elazar-b-shimon» ∧ firstImpure = false))

theorem complementary_concerns (firstImpure : Bool) :
    concern «rebbi-yose-b-rebbu-abun» «rabi» firstImpure ↔
      ¬ concern «rebbi-yose-b-rebbu-abun» «rabbi-elazar-b-shimon» firstImpure := by
  cases firstImpure <;> simp [concern, «rabi», «rabbi-elazar-b-shimon»]

end Talmud.DemaiAccounts
