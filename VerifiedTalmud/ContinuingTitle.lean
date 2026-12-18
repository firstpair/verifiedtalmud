import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ContinuingTitle
open Catalog
set_option autoImplicit false

def continues (p : Person) (a k : Prop) := p=«rabbi-yochanan-b-napacha» ∧ (a ∧ k)

def attribution13 : List String := ["פצוע", "דכא", "וכו':", "מאן", "תנא", "משתמרת", "לביאה", "פסולה", "דאורייתא", "אכלה", "א\"ר", "אלעזר", "במחלוקת", "שנויה", "ורבי", "אלעזר", "ורבי", "שמעון", "היא"]
def attribution14 : List String := ["ר'", "יוחנן", "אמר", "אפי'", "תימא", "ר'", "מאיר", "שאני", "הכא", "שכבר", "אכלה"]

def participant (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((attribution13.drop 10).take 2 = ["א\"ר", "אלעזר"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((attribution13.drop 14).take 2 = ["ורבי", "אלעזר"]) else
  if p = «shimon-bar-yochai» then decide ((attribution13.drop 16).take 2 = ["ורבי", "שמעון"]) else
  if p = «rabbi-meir» then decide ((attribution14.drop 5).take 2 = ["ר'", "מאיר"]) else
  false

theorem widow (a : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-meir» = true) ∧
    ((continues «rabbi-yochanan-b-napacha» a True ∧ ¬continues «rabbi-yochanan-b-napacha» a False) ↔ a) := by
  refine ⟨by decide, ?_⟩
  unfold continues at *
  grind

theorem restoration (k : Prop) : (participant «rabbi-elazar-b-pedat» = true ∧
     participant «rabbi-elazar-b-shamua» = true ∧
     participant «shimon-bar-yochai» = true ∧
     participant «rabbi-meir» = true) ∧
    (¬continues «rabbi-yochanan-b-napacha» False k ∧ (continues «rabbi-yochanan-b-napacha» True k ↔ k)) := by
  refine ⟨by decide, ?_⟩
  unfold continues at *
  grind

end Talmud.ContinuingTitle
