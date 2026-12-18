import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.SackClothing
open Catalog
set_option autoImplicit false

def analogy (p : Person) (c s : Prop) := p=«rav-yosef-b-chiyya» ∧ (c ∧ ¬s)

def attribution9 : List String := ["גמ׳", "אמר", "עולא", "וחילופיהן", "באיש", "אלמא", "קסבר", "עולא", "כל", "מידי", "דחזי", "לאיש", "לא", "חזי", "לאשה", "ומידי", "דחזי", "לאשה", "לא", "חזי", "לאיש"]

def participant (p : Person) : Bool :=
  if p = «ulla» then decide ((attribution9.drop 1).take 2 = ["אמר", "עולא"]) else
  false

theorem limit (c s : Prop) (h : analogy «rav-yosef-b-chiyya» c s) : (participant «ulla» = true) ∧
    (¬(c → s) ∧ ¬analogy «rav-yosef-b-chiyya» c True) := by
  refine ⟨by decide, ?_⟩
  unfold analogy at *
  grind

theorem contrast (c s : Prop) (x : analogy «rav-yosef-b-chiyya» c s) (d : Prop) (y : ¬analogy «rav-yosef-b-chiyya» c d) : (participant «ulla» = true) ∧
    (¬s ∧ d) := by
  refine ⟨by decide, ?_⟩
  unfold analogy at *
  grind

end Talmud.SackClothing
