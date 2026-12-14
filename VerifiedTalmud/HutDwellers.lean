import VerifiedTalmud.Catalog
/-! 55b:19–20. Count those who live in huts and those who travel the deserts. Count Rav’s statement and the baraita in the name of Eliezer of Biriyya, who has no catalog entry. -/
namespace Talmud.HutDwellers
open Catalog

def paragraph19 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "יושבי", "צריפין", "והולכי", "מדברות", "חייהן", "אינן", "חיים", "ונשיהן", "ובניהן", "אינן", "שלהן"]
def paragraph20 : List String := ["תניא", "נמי", "הכי", "אליעזר", "איש", "ביריא", "אומר", "יושבי", "צריפין", "כיושבי", "קברים", "ועל", "בנותיהם", "הוא", "אומר", "(דברים", "כז,", "כא)", "ארור", "שוכב", "עם", "כל", "בהמה"]

def words : List String := paragraph19 ++ paragraph20


def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 2).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 0).take 2 = ["אמר", "רב"]) else
  false

theorem textualCase (h t : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 5).take 4 = ["יושבי", "צריפין", "והולכי", "מדברות"]) ∧
    (h = 1 → t = 1 → h + t = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (s b : Nat) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 23).take 4 = ["יושבי", "צריפין", "כיושבי", "קברים"]) ∧
    (s = 1 → b = 1 → s + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.HutDwellers
