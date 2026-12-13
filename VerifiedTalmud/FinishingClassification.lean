import VerifiedTalmud.Catalog

namespace Talmud.FinishingClassification
open Catalog

/- SOURCE: Shabbat 102b:9.
MODELING: Yohanan reads chiseling as an instance of finishing. Count distinct categories represented by the two listed acts in a single accounting period, assuming one count per category. -/

def finishingClassification (p : Person) (chisel : Prop) (hammer : Prop) (count : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (((chisel ∨ hammer) ∧ count=1) ∨ (¬chisel ∧ ¬hammer ∧ count=0))

theorem criterion (chisel : Prop) (hammer : Prop) (count : Nat) (h : finishingClassification «rabbi-yochanan-b-napacha» chisel hammer count) : count≤1 := by
  unfold finishingClassification at *
  grind

theorem consequence (hammer : Prop) : finishingClassification «rabbi-yochanan-b-napacha» False hammer 0 ∧ finishingClassification «rabbi-yochanan-b-napacha» True hammer 1 ↔ ¬hammer := by
  unfold finishingClassification at *
  grind

end Talmud.FinishingClassification
