import VerifiedTalmud.Catalog
/-! 46b:12–13. Count one for an unresolved contradiction and zero for a resolved one. The first flag records that the condition was stated in both its positive and negative forms. -/
namespace Talmud.DoubledConditionAnswer
open Catalog

def paragraph12 : List String := ["אמר", "רבא", "דרבי", "יהודה", "אדרבי", "יהודה", "קשיא", "דרבנן", "אדרבנן", "לא", "קשיא"]
def paragraph13 : List String := ["אלא", "אמר", "רבא", "דר'", "יהודה", "אדר'", "יהודה", "לא", "קשיא", "כדשנינן", "דרבנן", "אדרבנן", "לא", "קשיא", "מאן", "חכמים", "ר'", "מאיר", "דאמר", "בעינן", "תנאי", "כפול", "והכא", "במאי", "עסקינן", "בדלא", "כפליה", "לתנאיה:"]

def words : List String := paragraph12 ++ paragraph13
abbrev effective (doubled needDouble : Bool) := doubled || !needDouble

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 3).take 1 = ["יהודה"]) else
  if p = «rabbi-meir» then decide ((words.drop 28).take 1 = ["מאיר"]) else
  false

theorem textualCase (r s : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 2).take 9 = ["דרבי", "יהודה", "אדרבי", "יהודה", "קשיא", "דרבנן", "אדרבנן", "לא", "קשיא"]) ∧
    (r = 1 → s = 0 → r + s = 1) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-meir» = true ∧
     (words.drop 25).take 8 = ["מאן", "חכמים", "ר'", "מאיר", "דאמר", "בעינן", "תנאי", "כפול"] ∧
     (words.drop 36).take 3 = ["בדלא", "כפליה", "לתנאיה:"]) ∧
    (effective d true = false ↔ d = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.DoubledConditionAnswer
