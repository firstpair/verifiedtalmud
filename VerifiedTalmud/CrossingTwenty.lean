import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.CrossingTwenty
open Catalog
set_option autoImplicit false

def explanation (p : Person) (reminder rabbinic : Prop) (first : Prop) :=
  p = «rabbah-b-nachmani» ∧ ((first ∧ reminder) ∨ (¬first ∧ rabbinic))

def attribution20 : List String := ["אמר", "רבא", "מפרזקי'", "סוכה", "דליחיד", "היא", "לא", "מדכר", "מבוי", "דלרבים", "מדכרי", "אהדדי"]
def attribution21 : List String := ["רבינא", "אמר", "סוכה", "דאורייתא", "אחמירו", "בה", "רבנן", "מבוי", "דרבנן", "לא", "אחמירו", "ביה", "רבנן"]

def participant (p : Person) : Bool :=
  if p = «rava-of-parzakya» then decide ((attribution20.drop 1).take 2 = ["רבא", "מפרזקי'"]) else
  if p = «ravina-(i)» then decide ((attribution21.drop 0).take 1 = ["רבינא"]) else
  false

theorem agreement (m r : Prop) :
    (participant «rava-of-parzakya» = true ∧
     participant «ravina-(i)» = true) ∧
    ((explanation «rabbah-b-nachmani» m r True ↔ explanation «rabbah-b-nachmani» m r False) ↔
    (m ↔ r)) := by
  refine ⟨by decide, ?_⟩
  unfold explanation at *
  grind

theorem separation (m r : Prop) :
    (participant «rava-of-parzakya» = true ∧
     participant «ravina-(i)» = true) ∧
    ((explanation «rabbah-b-nachmani» m r True ∧ ¬explanation «rabbah-b-nachmani» m r False) ↔
    m ∧ ¬r) := by
  refine ⟨by decide, ?_⟩
  unfold explanation at *
  grind

end Talmud.CrossingTwenty
