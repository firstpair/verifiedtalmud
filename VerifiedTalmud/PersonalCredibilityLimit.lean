import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PersonalCredibilityLimit
open Catalog
set_option autoImplicit false

def scope (p : Person) (q s c : Prop) := p=«rav-yosef-b-chiyya» ∧ ((c → q ∧ s))

def attribution4 : List String := ["אמר", "רב", "נחמן", "הלכה", "כר'", "יהודה", "אמר", "רב", "יוסף", "לא", "אמרה", "אלא", "בינו", "לבין", "עצמו", "ולעצמו"]

def participant (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((attribution4.drop 1).take 2 = ["רב", "נחמן"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution4.drop 4).take 2 = ["כר'", "יהודה"]) else
  false

theorem outside (q s c : Prop) (h : scope «rav-yosef-b-chiyya» q s c) (k : ¬q ∨ ¬s) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬c) := by
  refine ⟨by decide, ?_⟩
  unfold scope at *
  grind

theorem strict (q s : Prop) : (participant «rav-nachman-b-yaakov» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((scope «rav-yosef-b-chiyya» q s True ↔ q ∧ s) ∧ scope «rav-yosef-b-chiyya» q s False) := by
  refine ⟨by decide, ?_⟩
  unfold scope at *
  grind

end Talmud.PersonalCredibilityLimit
