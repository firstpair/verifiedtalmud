import VerifiedTalmud.Catalog
/-! 100b:9. The first flag marks a resolution that answers a need, the second that the tanna already discusses both cases. It is a mistake. The tanna is already dealing with both cases, so the resolution adds nothing, whatever its other merits. -/
namespace Talmud.RavAshisResolutionAMistake
open Catalog

def words : List String := ["והא", "דרב", "אשי", "בדותא", "היא", "מכדי", "עלה", "קאי", "זה", "וזה", "מיבעי", "ליה", "אלא", "ש\"מ", "בדותא", "היא"]

abbrev valid (resolutionNeeded alreadyDiscussed : Bool) : Bool := resolutionNeeded && !alreadyDiscussed

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 1).take 2 = ["דרב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["והא", "דרב", "אשי", "בדותא", "היא"]) ∧
    (valid true true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 5).take 7 = ["מכדי", "עלה", "קאי", "זה", "וזה", "מיבעי", "ליה"]) ∧
    (valid r true = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.RavAshisResolutionAMistake
