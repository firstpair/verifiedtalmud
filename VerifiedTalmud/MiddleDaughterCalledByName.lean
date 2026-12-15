import VerifiedTalmud.Catalog
/-! 64b:15–16. The inputs are the daughter’s place in birth order (from 0) and the number of daughters. Abaye says that within one group the elder is the actual eldest and the younger the actual youngest, while a middle daughter is called by her name. The flag marks daughters in two groups (from two mothers), the number counts the groups. Abaye limits the dispute between Rabbi Meir and Rabbi Yose (named in the English) to two groups; Rav Adda bar Mattana then challenges this. He is taken to be the catalog’s Rav Adda bar Matna (רב אדא בר מתנא). -/
namespace Talmud.MiddleDaughterCalledByName
open Catalog

def paragraph15 : List String := ["אמר", "אביי", "מחלוקת", "בשתי", "כיתי", "בנות", "אבל", "בכת", "אחת", "דברי", "הכל", "גדולה", "ממש", "קטנה", "ממש", "אמצעית", "בשמה", "קרי", "לה"]
def paragraph16 : List String := ["אמר", "ליה", "רב", "אדא", "בר", "מתנה", "לאביי", "אלא", "מעתה"]

def words : List String := paragraph15 ++ paragraph16
abbrev calledAs (position total : Nat) : String := if position = 0 then "elder" else if position + 1 = total then "younger" else "by name"
abbrev disputeApplies (twoGroups : Bool) (groups : Nat) : Bool := twoGroups && decide (2 ≤ groups)

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 0).take 2 = ["אמר", "אביי"]) else
  if p = «rav-adda-b-matna» then decide ((words.drop 21).take 4 = ["רב", "אדא", "בר", "מתנה"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (words.drop 11).take 8 = ["גדולה", "ממש", "קטנה", "ממש", "אמצעית", "בשמה", "קרי", "לה"]) ∧
    (calledAs 0 3 = "elder" ∧ calledAs 2 3 = "younger" ∧ calledAs 1 3 = "by name") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     inPassage «rav-adda-b-matna» = true ∧
     (words.drop 19).take 7 = ["אמר", "ליה", "רב", "אדא", "בר", "מתנה", "לאביי"]) ∧
    (disputeApplies true 2 = true ∧ disputeApplies false 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MiddleDaughterCalledByName
