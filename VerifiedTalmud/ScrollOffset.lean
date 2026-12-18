import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ScrollOffset
open Catalog
set_option autoImplicit false

def distinctive (p : Person) (m w : Nat) := p=«rava» ∧ (m<w ∨ w<m)

def attribution21 : List String := ["אמר", "רב", "יהודה", "אמר", "שמואל", "הקורא", "במגילה", "הכתובה", "בין", "הכתובים", "לא", "יצא", "אמר", "רבא", "לא", "אמרן", "אלא", "דלא", "מחסרא", "ומייתרא", "פורתא", "אבל", "מחסרא", "ומייתרא", "פורתא", "לית", "לן", "בה"]

def participant (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((attribution21.drop 1).take 2 = ["רב", "יהודה"]) else
  if p = «shmuel-(amora)» then decide ((attribution21.drop 4).take 1 = ["שמואל"]) else
  false

theorem resize (m w k : Nat) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((distinctive «rava» (m+k) (w+k) ↔ distinctive «rava» m w) ∧ (¬distinctive «rava» (m+k) w ↔ m+k=w)) := by
  refine ⟨by decide, ?_⟩
  unfold distinctive at *
  grind

theorem crossing (m w k : Nat) (x : m<w) : (participant «rav-yehudah-b-yechezkel» = true ∧
     participant «shmuel-(amora)» = true) ∧
    ((¬distinctive «rava» (m+k) w ↔ k=w-m) ∧ distinctive «rava» (m+(w-m)+1) w) := by
  refine ⟨by decide, ?_⟩
  unfold distinctive at *
  grind

end Talmud.ScrollOffset
