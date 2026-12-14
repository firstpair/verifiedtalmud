import VerifiedTalmud.Catalog
/-! 74a:2. The flags record that injuring a limb would have sufficed and that the rescuer did so. The tanna cited has no catalog entry and is not named in the theorem. Abaye confines the case to one where it would have sufficed. -/
namespace Talmud.SavingByLimb
open Catalog

def words : List String := ["אביי", "אמר", "ביכול", "להציל", "באחד", "מאבריו", "ורבי", "יונתן", "בן", "שאול", "היא", "דתניא", "רבי", "יונתן", "בן", "שאול", "אומר", "רודף", "שהיה", "רודף", "אחר", "חבירו", "להורגו", "ויכול", "להצילו", "באחד", "מאבריו", "ולא", "הציל", "נהרג", "עליו"]

abbrev executed (couldSaveByLimb saved : Bool) := couldSaveByLimb && !saved

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 1 = ["אביי"]) else
  false

theorem textualCase (c s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 23).take 8 = ["ויכול", "להצילו", "באחד", "מאבריו", "ולא", "הציל", "נהרג", "עליו"]) ∧
    (executed c s = true ↔ c = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases s <;> decide

theorem consequence (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 2).take 4 = ["ביכול", "להציל", "באחד", "מאבריו"]) ∧
    (executed false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SavingByLimb
