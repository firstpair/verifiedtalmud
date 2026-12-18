import VerifiedTalmud.Catalog
/-! 34a:12–13. The flag says whether the item is of those burned. Their ash is permitted. -/
namespace Talmud.UncertainBirdSinOffering
open Catalog

def paragraph12 : List String := ["חטאת", "העוף", "כו'", "תניא", "א\"ר", "יהודה", "חטאת", "העוף", "הבאה", "על", "הספק", "יטילנה", "לאמה", "ומנתחה", "אבר", "אבר", "וזורקן", "לאמה", "ומתגלגלת", "והולכת", "לנחל", "קדרון"]
def paragraph13 : List String := ["כל", "הנקברין", "לא", "ישרפו", "כו'", "מ\"ט", "משום", "דנקברין", "אפרן", "אסור", "ונשרפין", "אפרן", "מותר"]

def words : List String := paragraph12 ++ paragraph13
abbrev ashPermitted2336 (burned : Bool) := burned

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 28).take 4 = ["משום", "דנקברין", "אפרן", "אסור"]) ∧
    (ashPermitted2336 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 32).take 3 = ["ונשרפין", "אפרן", "מותר"]) ∧
    (ashPermitted2336 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UncertainBirdSinOffering
