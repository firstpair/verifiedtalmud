import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.PilgrimLegs
open Catalog
set_option autoImplicit false

def texts (p : Person) (r k a : Prop) := p=«rabbi-tanchum» ∧ ((r ∨ k) ∧ ¬(r ∧ k) ∧ (k ∨ a))

def attribution12 : List String := ["והא", "רגלים", "מבעי", "ליה", "פרט", "לבעלי", "קבין", "ההוא", "מפעמים", "נפקא", "דתניא", "פעמים", "אין", "פעמים", "אלא", "רגלים", "וכן", "הוא", "אומר", "(ישעיהו", "כו,", "ו)", "תרמסנה", "רגל", "רגלי", "עני", "פעמי", "דלים", "ואומר", "(שיר", "השירים", "ז,", "ב)", "מה", "יפו", "פעמיך", "בנעלים", "בת", "נדיב"]

def participant (p : Person) : Bool :=
  if p = «isaiah» then decide ((attribution12.drop 19).take 1 = ["(ישעיהו"]) else
  false

theorem release (r k a : Prop) (x : texts «rabbi-tanchum» r k a) : (participant «isaiah» = true) ∧
    ((r → a) ∧ (¬a → k ∧ ¬r)) := by
  refine ⟨by decide, ?_⟩
  unfold texts at *
  grind

theorem allocation (a : Prop) : (participant «isaiah» = true) ∧
    ((texts «rabbi-tanchum» True False a ↔ a) ∧ texts «rabbi-tanchum» False True a) := by
  refine ⟨by decide, ?_⟩
  unfold texts at *
  grind

end Talmud.PilgrimLegs
