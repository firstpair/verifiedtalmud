import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.RibMajority
open Catalog
set_option autoImplicit false

def major (p : Person) (l r : Nat) := p=«rabbi-yochanan-b-napacha» ∧ l≤11 ∧ r≤11 ∧ l+r>11

def attribution6 : List String := ["אמר", "זעירי", "ומחציין", "כלפי", "שדרה", "אמר", "רבה", "בר", "בר", "חנה", "אמר", "רבי", "יוחנן", "ובצלעות", "גדולות", "שיש", "בהן", "מוח"]

def participant (p : Person) : Bool :=
  if p = «zeiri» then decide ((attribution6.drop 0).take 2 = ["אמר", "זעירי"]) else
  if p = «rabbah-bar-bar-chanah» then decide ((attribution6.drop 5).take 5 = ["אמר", "רבה", "בר", "בר", "חנה"]) else
  false

theorem bilateral (l r : Nat) (x : major «rabbi-yochanan-b-napacha» l r) : (participant «zeiri» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (l>0 ∧ r>0 ∧ (l≥6 ∨ r≥6)) := by
  refine ⟨by decide, ?_⟩
  unfold major at *
  grind

theorem boundary (l r : Nat) (x : major «rabbi-yochanan-b-napacha» l r) : (participant «zeiri» = true ∧
     participant «rabbah-bar-bar-chanah» = true) ∧
    (¬major «rabbi-yochanan-b-napacha» (l-1) r ↔ r=12-l) := by
  refine ⟨by decide, ?_⟩
  unfold major at *
  grind

end Talmud.RibMajority
