import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ArgovCities
open Catalog
set_option autoImplicit false

def walled (p : Person) (n x s : Nat) := p=«rabbi-yishmael-b-yose» ∧ (x≤n ∧ x≤60 ∧ s=60-x)

def attribution9 : List String := ["אלא", "כי", "הני", "תנאי", "דתניא", "אמר", "רבי", "ישמעאל", "ברבי", "יוסי", "למה", "מנו", "חכמים", "את", "אלו", "שכשעלו", "בני", "הגולה", "מצאו", "את", "אלו", "וקידשום", "אבל", "הראשונות", "בטלו", "משבטלה", "הארץ", "אלמא", "קסבר", "קדושה", "ראשונה", "קידשה", "לשעתה", "ולא", "קידשה", "לעתיד", "לבוא"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((attribution9.drop 8).take 2 = ["ברבי", "יוסי"]) else
  false

theorem omitted (n x s : Nat) (h : walled «rabbi-yishmael-b-yose» n x s) (k : n<60) : (participant «rabbi-yose-b-chalafta» = true) ∧
    (0<s ∧ 60≤s+n) := by
  refine ⟨by decide, ?_⟩
  unfold walled at *
  grind

theorem nine (x s : Nat) (h : walled «rabbi-yishmael-b-yose» 9 x s) : (participant «rabbi-yose-b-chalafta» = true) ∧
    (51≤s ∧ (s=51 ↔ x=9)) := by
  refine ⟨by decide, ?_⟩
  unfold walled at *
  grind

end Talmud.ArgovCities
