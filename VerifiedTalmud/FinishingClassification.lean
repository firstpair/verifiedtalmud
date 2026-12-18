import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.FinishingClassification
open Catalog

/- SOURCE: Shabbat 102b:9.
MODELING: Yohanan reads chiseling as an instance of finishing. Count distinct categories represented by the two listed acts in a single accounting period, assuming one count per category. -/

def finishingClassification (p : Person) (chisel : Prop) (hammer : Prop) (count : Nat) := p=«rabbi-yochanan-b-napacha» ∧ (((chisel ∨ hammer) ∧ count=1) ∨ (¬chisel ∧ ¬hammer ∧ count=0))

def attribution9 : List String := ["בעא", "מיניה", "רב", "נתן", "בר", "אושעיא", "מרבי", "יוחנן", "מסתת", "משום", "מאי", "מיחייב", "אחוי", "ליה", "בידיה", "משום", "מכה", "בפטיש", "והאנן", "תנן", "המסתת", "והמכה", "בפטיש", "אימא", "המסתת", "המכה", "בפטיש"]

def participant (p : Person) : Bool :=
  if p = «rav-natan-b-oshaya» then decide ((attribution9.drop 2).take 4 = ["רב", "נתן", "בר", "אושעיא"]) else
  false

theorem criterion (chisel : Prop) (hammer : Prop) (count : Nat) (h : finishingClassification «rabbi-yochanan-b-napacha» chisel hammer count) : (participant «rav-natan-b-oshaya» = true) ∧
    (count≤1) := by
  refine ⟨by decide, ?_⟩
  unfold finishingClassification at *
  grind

theorem consequence (hammer : Prop) : (participant «rav-natan-b-oshaya» = true) ∧
    (finishingClassification «rabbi-yochanan-b-napacha» False hammer 0 ∧ finishingClassification «rabbi-yochanan-b-napacha» True hammer 1 ↔ ¬hammer) := by
  refine ⟨by decide, ?_⟩
  unfold finishingClassification at *
  grind

end Talmud.FinishingClassification
