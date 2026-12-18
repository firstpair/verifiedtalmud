import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.GeneralPrecedent
open Catalog
set_option autoImplicit false

def precedent (p : Person) (e s j : Prop) := p=«rav» ∧ ((e → s) ∧ (¬e → j) ∧ ¬(s ∧ j))

def attribution1 : List String := ["שלש", "חצירות", "של", "שני", "בתים", "ואמר", "רב", "חמא", "בר", "גוריא", "אמר", "רב", "הלכה", "כרבי", "שמעון", "ומאן", "פליג", "עליה", "רבי", "יהודה", "והא", "אמרת", "רבי", "יהודה", "ור\"ש", "הלכה", "כרבי", "יהודה"]

def participant (p : Person) : Bool :=
  if p = «rav-hama-b-gurya» then decide ((attribution1.drop 5).take 5 = ["ואמר", "רב", "חמא", "בר", "גוריא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution1.drop 15).take 5 = ["ומאן", "פליג", "עליה", "רבי", "יהודה"]) else
  false

theorem override (e s j : Prop) (x : precedent «rav» e s j) : (participant «rav-hama-b-gurya» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    ((s ↔ e) ∧ (j ↔ ¬e)) := by
  refine ⟨by decide, ?_⟩
  unfold precedent at *
  grind

theorem defaultCase (e s j : Prop) (x : precedent «rav» e s j) (y : s) : (participant «rav-hama-b-gurya» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (¬precedent «rav» False s j ∧ ¬j) := by
  refine ⟨by decide, ?_⟩
  unfold precedent at *
  grind

end Talmud.GeneralPrecedent
