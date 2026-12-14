import VerifiedTalmud.Catalog
/-! 24b:16–18. Rav Naḥman says in ordinary garments, Rav Sheshet in sacred garments; the function marks the view that they wore sacred garments. After the lottery the attendants stripped the priests, leaving only the breeches. The model counts an ordinary priest’s four garments (an assumption from the Torah, not stated here) and the one left after stripping. -/
namespace Talmud.LotteryInWhichGarments
open Catalog

def paragraph16 : List String := ["במה", "מפיסין", "רב", "נחמן", "אמר", "בבגדי", "חול", "ורב", "ששת", "אמר", "בבגדי", "קדש"]
def paragraph17 : List String := ["רב", "נחמן", "אמר", "בבגדי", "חול", "דאי", "אמרת", "בבגדי", "קדש", "איכא", "בעלי", "זרועות", "דחמסי", "ועבדי", "רב", "ששת", "אמר", "בבגדי", "קדש", "דאי", "אמרת", "בבגדי", "חול", "אגב", "חביבותיה", "מיקרו", "ועבדי"]
def paragraph18 : List String := ["אמר", "רב", "נחמן", "מנא", "אמינא", "לה", "דתנן", "מסרון", "לחזנין", "והיו", "מפשיטין", "אותן", "את", "בגדיהן", "ולא", "היו", "מניחין", "עליהן", "אלא", "מכנסים", "בלבד"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18
abbrev sacredAtLottery (p : Person) : Bool := decide (p = «rav-sheshet»)
abbrev garmentsLeft (stripped : Bool) : Nat := if stripped then 1 else 4

def inPassage (p : Person) : Bool :=
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 2).take 2 = ["רב", "נחמן"]) else
  if p = «rav-sheshet» then decide ((words.drop 26).take 2 = ["רב", "ששת"]) else
  false

theorem textualCase  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 2).take 10 = ["רב", "נחמן", "אמר", "בבגדי", "חול", "ורב", "ששת", "אמר", "בבגדי", "קדש"]) ∧
    (sacredAtLottery «rav-nachman-b-yaakov» = false ∧ sacredAtLottery «rav-sheshet» = true ∧ ∀ p : Person, sacredAtLottery p = true → p = «rav-sheshet») := by
  refine ⟨by decide, ?_⟩
  exact ⟨by decide, by decide, fun p h => of_decide_eq_true h⟩

theorem consequence  :
    (inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 53).take 7 = ["ולא", "היו", "מניחין", "עליהן", "אלא", "מכנסים", "בלבד"]) ∧
    (garmentsLeft true = 1 ∧ garmentsLeft false - garmentsLeft true = 3) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LotteryInWhichGarments
