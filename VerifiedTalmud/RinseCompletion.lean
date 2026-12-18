import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RinseCompletion
open Catalog
set_option autoImplicit false

def rinse (p : Person) (r c a : Prop) := p=«rav-yosef-b-chiyya» ∧ ((r → c) ∧ (c → a))

def attribution9 : List String := ["כל", "שלא", "בא", "בחמין", "וכו':", "הדיח", "מאי", "אמר", "רב", "יוסף", "הדיח", "חייב", "חטאת", "אמר", "מר", "בריה", "דרבינא", "אף", "אנן", "נמי", "תנינא", "חוץ", "ממליח", "ישן", "וקולייס", "האיספנין", "שהדחתן", "זו", "היא", "גמר", "מלאכתן", "שמע", "מינה"]

def participant (p : Person) : Bool :=
  if p = «mar-b-ravina» then decide ((attribution9.drop 14).take 3 = ["מר", "בריה", "דרבינא"]) else
  false

theorem complete (r c a : Prop) (h : rinse «rav-yosef-b-chiyya» r c a) : (participant «mar-b-ravina» = true) ∧
    ((r → a) ∧ (¬a → ¬r ∧ ¬c)) := by
  refine ⟨by decide, ?_⟩
  unfold rinse at *
  grind

theorem ordinary (r a : Prop) : (participant «mar-b-ravina» = true) ∧
    ((rinse «rav-yosef-b-chiyya» r False a ∧ ¬a) ↔ ¬r ∧ ¬a) := by
  refine ⟨by decide, ?_⟩
  unfold rinse at *
  grind

end Talmud.RinseCompletion
