import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ReplacementPair
open Catalog
set_option autoImplicit false

def unused (p : Person) (f : Prop) := p=«rabbi-yochanan-b-napacha» ∧ f ∨ p=«rav» ∧ ¬f

def attribution4 : List String := ["תנן", "רבי", "יהודה", "אומר", "תמות", "בשלמא", "לרבי", "יוחנן", "דאמר", "שני", "שבזוג", "ראשון", "ירעה", "לרבי", "יהודה", "ימות", "מתכפר", "בשני", "שבזוג", "שני"]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution4.drop 0).take 4 = ["תנן", "רבי", "יהודה", "אומר"]) else
  false

theorem opposite (f : Prop) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((unused «rabbi-yochanan-b-napacha» f ↔ ¬unused «rav» f) ∧ (unused «rav» f ↔ unused «rabbi-yochanan-b-napacha» (¬f))) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav» := by decide
  unfold unused at *
  grind

theorem which (p : Person) (f : Prop) (h : unused p f) : (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((f ↔ p=«rabbi-yochanan-b-napacha») ∧ (¬f ↔ p=«rav»)) := by
  refine ⟨by decide, ?_⟩
  have distinct : «rabbi-yochanan-b-napacha» ≠ «rav» := by decide
  unfold unused at *
  grind

end Talmud.ReplacementPair
