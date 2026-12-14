import VerifiedTalmud.Catalog
/-! 72a:5–6. The sums 100 and 20 are illustrative. The other branch stands for the first opinion in the case where the interest was not yet fixed as a loan. Rabbi Meir fines the lender and allows nothing; the Sages allow the principal only. The second flag marks the interest. -/
namespace Talmud.InterestOwedByAConvert
open Catalog

def paragraph5 : List String := ["רבי", "יוסי", "אומר", "נכרי", "שלוה", "מעות", "מישראל", "ברבית", "בין", "כך", "ובין", "כך", "גובה", "את", "הקרן", "וגובה", "את", "הרבית", "אמר", "רבא", "אמר", "רב", "חסדא", "אמר", "רב", "הונא", "הלכה", "כרבי", "יוסי", "אמר", "רבא", "מאי", "טעמא", "דרבי", "יוסי", "כדי", "שלא", "יאמרו", "בשביל", "מעותיו", "נתגייר", "זה"]
def paragraph6 : List String := ["תנו", "רבנן", "שטר", "שכתוב", "בו", "רבית", "קונסין", "אותו", "ואינו", "גובה", "לא", "את", "הקרן", "ולא", "את", "הרבית", "דברי", "רבי", "מאיר", "וחכמים", "אומרים", "גובה", "את", "הקרן", "ואינו", "גובה", "את", "הרבית", "במאי", "קמיפלגי", "רבי", "מאיר", "סבר", "קנסינן", "התירא", "משום", "איסורא", "ורבנן", "סברי", "לא", "קנסינן", "התירא", "משום", "איסורא"]

def words : List String := paragraph5 ++ paragraph6
abbrev due (principal interest : Nat) (followsYose : Bool) : Nat := if followsYose then principal + interest else principal
abbrev collectsFromNote (followsMeir interest : Bool) := !followsMeir && !interest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chalafta» then decide ((words.drop 0).take 4 = ["רבי", "יוסי", "אומר", "נכרי"]) else
  if p = «rava» then decide ((words.drop 18).take 8 = ["אמר", "רבא", "אמר", "רב", "חסדא", "אמר", "רב", "הונא"]) else
  if p = «rav-chisda» then decide ((words.drop 20).take 6 = ["אמר", "רב", "חסדא", "אמר", "רב", "הונא"]) else
  if p = «rav-huna» then decide ((words.drop 23).take 4 = ["אמר", "רב", "הונא", "הלכה"]) else
  if p = «rabbi-meir» then decide ((words.drop 58).take 3 = ["דברי", "רבי", "מאיר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 12).take 6 = ["גובה", "את", "הקרן", "וגובה", "את", "הרבית"]) ∧
    (due 100 20 true = 120 ∧ due 100 20 false = 100) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m i : Bool) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rava» = true ∧
     inPassage «rav-chisda» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 44).take 6 = ["שטר", "שכתוב", "בו", "רבית", "קונסין", "אותו"]) ∧
    (collectsFromNote m i = true ↔ m = false ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases i <;> decide

end Talmud.InterestOwedByAConvert
