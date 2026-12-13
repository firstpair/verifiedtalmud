import VerifiedTalmud.Catalog

namespace Talmud.AbsentBuyer
open Catalog

/- SOURCE: Arakhin 32a:1–4.
MODELING: The ordinance repairs the absent holdout case. Compare two hypothetical pre-ordinance rules, restricting the first to the inference about unwilling recipients. No adjudication of the transmitted versions. -/

def baseline (present consent broad : Prop) := consent ∨ (broad ∧ present)
def enacted (p : Person) (present consent broad : Prop) :=
  p = «hillel» ∧ (baseline present consent broad ∨ ¬ present)

theorem hidden (b : Prop) :
    ¬ baseline False False b ∧ enacted «hillel» False False b := by
  simp [baseline,enacted]

theorem test (p c : Prop) :
    enacted «hillel» p c True ∧ ¬ enacted «hillel» p c False ↔ p ∧ ¬ c := by
  by_cases h : p <;> simp [enacted,baseline,h]

def second (reader : Person) (present consent : Prop) :=
  reader = «rava» ∧ baseline present consent True

theorem secondReading (present consent : Prop) (h : present) :
    second «rava» present consent ∧
      (enacted «hillel» present consent False ↔ consent) := by
  simp [second,baseline,enacted,h]

end Talmud.AbsentBuyer
