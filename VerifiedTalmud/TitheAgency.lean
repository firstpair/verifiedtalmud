import VerifiedTalmud.Catalog

namespace Talmud.TitheAgency
open Catalog

/- SOURCE: Jerusalem Talmud Maaser Sheni 4:3:1,3.
MODELING: Yoḥanan’s condition is necessary. Model eligibility for the fifth, without asserting that the two ownership facts supply every other condition. The Hebrew’s paired requirement and crossed examples control the scope. -/

def eligible (reader : Person) (produce money : Prop) :=
  reader = «rabbi-yochanan-b-napacha» ∧ produce ∧ money

theorem excluded (p m : Prop) :
    ¬ eligible «rabbi-yochanan-b-napacha» p m ↔ ¬ p ∨ ¬ m := by
  by_cases h : p <;> simp [eligible,h]

theorem crossed (p : Prop) :
    ¬ eligible «rabbi-yochanan-b-napacha» p (¬ p) ∧
    ¬ eligible «rabbi-yochanan-b-napacha» (¬ p) p := by
  by_cases h : p <;> simp [eligible,h]

theorem mistranslation (p m : Prop) :
    ¬ eligible «rabbi-yochanan-b-napacha» p m ∧ ¬ (¬ p ∧ ¬ m) ↔
      (p ∧ ¬ m) ∨ (m ∧ ¬ p) := by
  by_cases a : p <;> by_cases b : m <;> simp [eligible,a,b]

end Talmud.TitheAgency
