import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 36b:1–2. The names follow Exodus, six on each stone of the ephod; Rachel had two sons and the handmaids four. With one son of Rachel at each end, the r and h of the second stone add up so the handmaids fill all the places between. -/
namespace Talmud.SonsOfLeahInBirthOrder
open Catalog

def paragraph1 : List String := ["לא", "כדרך", "שחלוקין", "בחומש", "הפקודים", "חלוקין", "באבני", "אפוד", "אלא", "כדרך", "שחלוקין", "בחומש", "שני"]
def paragraph2 : List String := ["כיצד", "בני", "לאה", "כסידרן", "בני", "רחל", "אחד", "מכאן", "ואחד", "מכאן", "ובני", "שפחות", "באמצע"]

def words : List String := paragraph1 ++ paragraph2
abbrev firstStone : Nat := 6
abbrev secondStone (rachel handmaids : Nat) : Nat := rachel + handmaids


def participant (p : Person) : Bool :=
  if p = «leah» then decide ((paragraph2.drop 2).take 1 = ["לאה"]) else
  if p = «rachel» then decide ((paragraph2.drop 5).take 1 = ["רחל"]) else
  false

theorem textualCase  :
    (participant «leah» = true ∧
     participant «rachel» = true) ∧
    (((words.drop 8).take 4 = ["אלא", "כדרך", "שחלוקין", "בחומש"]) ∧
    (firstStone = secondStone 2 4 ∧ firstStone + secondStone 2 4 = 12)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h : Nat) :
    (participant «leah» = true ∧
     participant «rachel» = true) ∧
    (((words.drop 14).take 12 = ["בני", "לאה", "כסידרן", "בני", "רחל", "אחד", "מכאן", "ואחד", "מכאן", "ובני", "שפחות", "באמצע"]) ∧
    (secondStone 2 h = 6 → h = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold secondStone
  omega

end Talmud.SonsOfLeahInBirthOrder
