import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ScrollMidpoint
open Catalog
set_option autoImplicit false

def half (p : Person) (a b : Nat) := p=«rav-yosef-b-chiyya» ∧ (a<b)

def attribution12 : List String := ["בעי", "רב", "יוסף", "וא\"ו", "דגחון", "מהאי", "גיסא", "או", "מהאי", "גיסא", "א\"ל", "ניתי", "ס\"ת", "ואימנינהו", "מי", "לא", "אמר", "רבה", "בר", "בר", "חנה", "לא", "זזו", "משם", "עד", "שהביאו", "ספר", "תורה", "ומנאום", "א\"ל", "אינהו", "בקיאי", "בחסירות", "ויתרות", "אנן", "לא", "בקיאינן"]

def participant (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((attribution12.drop 17).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  false

theorem sensitivity (a b : Nat) (h : half «rav-yosef-b-chiyya» a b) : (participant «rabbah-bar-bar-chanah» = true) ∧
    ((¬half «rav-yosef-b-chiyya» (a+1) b ↔ b=a+1) ∧ half «rav-yosef-b-chiyya» a (b+1)) := by
  refine ⟨by decide, ?_⟩
  unfold half at *
  grind

theorem robust (a b k : Nat) (h : half «rav-yosef-b-chiyya» a b) : (participant «rabbah-bar-bar-chanah» = true) ∧
    ((half «rav-yosef-b-chiyya» (a+k) b ↔ k<b-a) ∧ (b≤a+k ↔ b-a≤k)) := by
  refine ⟨by decide, ?_⟩
  unfold half at *
  grind

end Talmud.ScrollMidpoint
