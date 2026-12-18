import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

namespace Talmud.ThreeDurationValues
open Catalog

/- SOURCE: Niddah 38a:18–19.
MODELING: Treat Shmuel's three numbers as textual calendar alternatives, not a medical prediction. Measure distance from their two endpoints. -/

def window (p : Person) (days : Nat) := p=«shmuel-(amora)» ∧ (days=271 ∨ days=272 ∨ days=273)

def attribution18 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "ש\"מ", "קסבר", "רבי", "יהודה", "שיפורא", "גרים", "איני", "והא", "אמר", "שמואל", "אין", "אשה", "מתעברת", "ויולדת", "אלא", "למאתים", "ושבעים", "ואחד", "יום", "או", "למאתים", "ושבעים", "ושנים", "יום", "או", "למאתים", "ושבעים", "ושלשה"]

def participant (p : Person) : Bool :=
  if p = «rav-adda-bar-ahava-unspecified» then decide ((attribution18.drop 1).take 4 = ["רב", "אדא", "בר", "אהבה"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((attribution18.drop 7).take 2 = ["רבי", "יהודה"]) else
  false

theorem uniqueMidpoint (days : Nat) : (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (window «shmuel-(amora)» days → (days-271=273-days ↔ days=272)) := by
  refine ⟨by decide, ?_⟩
  unfold window at *
  grind

theorem pairSpread (short : Nat) (long : Nat) : (participant «rav-adda-bar-ahava-unspecified» = true ∧
     participant «rabbi-yehudah-b-ilai» = true) ∧
    (window «shmuel-(amora)» short → window «shmuel-(amora)» long → long≤short+2 ∧ (long=short+2 ↔ short=271 ∧ long=273)) := by
  refine ⟨by decide, ?_⟩
  unfold window at *
  grind

end Talmud.ThreeDurationValues
