import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.EggOutsideCount
open Catalog
set_option autoImplicit false

def dilution (e v : Nat) := (60*e≤v)

def attribution15 : List String := ["ביצה", "בששים", "ואין", "ביצה", "מן", "המנין:", "אמר", "ליה", "רב", "אידי", "בר", "אבין", "לאביי", "למימרא", "דיהבה", "טעמא", "והא", "אמרי", "אינשי", "כי", "מיא", "דביעי", "בעלמא"]

def participant (p : Person) : Bool :=
  if p = «rav-idi-bar-avin-unspecified» then decide ((attribution15.drop 8).take 4 = ["רב", "אידי", "בר", "אבין"]) else
  if p = «abaye» then decide ((attribution15.drop 12).take 1 = ["לאביי"]) else
  false

theorem total (e v : Nat) : (participant «rav-idi-bar-avin-unspecified» = true ∧
     participant «abaye» = true) ∧
    (dilution e v ↔ 61*e≤v+e) := by
  refine ⟨by decide, ?_⟩
  unfold dilution at *
  grind

theorem miscount (e v : Nat) : (participant «rav-idi-bar-avin-unspecified» = true ∧
     participant «abaye» = true) ∧
    ((dilution e (v+e) ∧ ¬(dilution e v)) ↔ 59*e≤v ∧ v<60*e) := by
  refine ⟨by decide, ?_⟩
  unfold dilution at *
  grind

end Talmud.EggOutsideCount
