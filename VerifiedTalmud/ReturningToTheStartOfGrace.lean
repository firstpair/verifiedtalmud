import VerifiedTalmud.Catalog
/-! 46b:5. Positions count blessings of grace from 0; the flag says Abaye’s view is followed. Rav Zevid reports Abaye that he returns to the beginning, wherever he stopped. The Rabbis say he returns to the place where he stopped, and the halakha follows them. -/
namespace Talmud.ReturningToTheStartOfGrace
open Catalog

def words : List String := ["להיכן", "הוא", "חוזר", "רב", "זביד", "משמיה", "דאביי", "אמר", "חוזר", "לראש", "ורבנן", "אמרי", "למקום", "שפסק", "והלכתא", "למקום", "שפסק:"]

abbrev resumeAt (abayeView : Bool) (stoppedAt : Nat) : Nat := if abayeView then 0 else stoppedAt

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 3).take 4 = ["רב", "זביד", "משמיה", "דאביי"]) else
  if p = «abaye» then decide ((words.drop 5).take 2 = ["משמיה", "דאביי"]) else
  false

theorem textualCase (s : Nat) :
    (inPassage «rav-zevid» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 3).take 7 = ["רב", "זביד", "משמיה", "דאביי", "אמר", "חוזר", "לראש"]) ∧
    (resumeAt true s = 0) := by
  refine ⟨by decide, ?_⟩
  simp [resumeAt]

theorem consequence (s : Nat) :
    (inPassage «rav-zevid» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 6 = ["ורבנן", "אמרי", "למקום", "שפסק", "והלכתא", "למקום"]) ∧
    (resumeAt false s = s ∧ resumeAt false s ≥ resumeAt true s) := by
  refine ⟨by decide, ?_⟩
  simp [resumeAt]

end Talmud.ReturningToTheStartOfGrace
