import VerifiedTalmud.Catalog
/-! 37a:3. A true flag denotes the individual opinion and a false flag the majority. Rav’s ruling agrees with treating Rabbi Yose as the individual. The passage asks why the ruling needed stating. -/
namespace Talmud.IndividualAgainstMajority
open Catalog

def words : List String := ["רבי", "יוסי", "אומר", "אפילו", "יש", "שם", "כ\"ג", "כו':", "אמר", "רב", "חננאל", "אמר", "רב", "אין", "הלכה", "כרבי", "יוסי", "פשיטא", "יחיד", "ורבים", "הלכה", "כרבים", "מהו", "דתימא", "נמוקו", "עמו", "קמ\"ל"]

abbrev followed (single : Bool) := !single

def inPassage (p : Person) : Bool :=
  if p = «rav-chananel» then decide ((words.drop 10).take 1 = ["חננאל"]) else
  if p = «rav» then decide ((words.drop 10).take 3 = ["חננאל", "אמר", "רב"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 15).take 2 = ["כרבי", "יוסי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 18).take 4 = ["יחיד", "ורבים", "הלכה", "כרבים"]) ∧
    (followed s = true ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rav-chananel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-yose-b-chalafta» = true ∧
     (words.drop 13).take 4 = ["אין", "הלכה", "כרבי", "יוסי"]) ∧
    (followed true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IndividualAgainstMajority
