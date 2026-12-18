import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ExileGrounds
open Catalog
set_option autoImplicit false

def reading (p : Person) (e l s : Prop) := p=«rav-yehudah-b-yechezkel» ∧ ((e → l) ∧ (l → ¬s))

def attribution13 : List String := ["אמר", "רב", "יהודה", "גלות", "מכפרת", "שלשה", "דברים", "שנאמר", "(כה", "אמר", "ה'", "וגו')", "היושב", "בעיר", "הזאת", "ימות", "בחרב", "ברעב", "ובדבר", "והיוצא", "ונפל", "אל", "הכשדים", "הצרים", "עליכם", "יחיה", "והיתה", "לו", "נפשו", "לשלל"]

def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((attribution13.drop 12).take 3 = ["היושב", "בעיר", "הזאת"]) else
  false

theorem exile (e l s : Prop) (x : reading «rav-yehudah-b-yechezkel» e l s) (h : s) : (participant «jeremiah» = true) ∧
    (¬l ∧ ¬e) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

theorem converse (s : Prop) : (participant «jeremiah» = true) ∧
    ((reading «rav-yehudah-b-yechezkel» False True s ∧ reading «rav-yehudah-b-yechezkel» True True s) ↔ ¬s) := by
  refine ⟨by decide, ?_⟩
  unfold reading at *
  grind

end Talmud.ExileGrounds
