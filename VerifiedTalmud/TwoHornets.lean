import VerifiedTalmud.Catalog
/-! 36a:10–11. Rav Pappa says there were two hornets, one in the days of Moses and one in the days of Joshua. Add one for each leader. -/
namespace Talmud.TwoHornets
open Catalog

def paragraph10 : List String := ["רב", "פפא", "אמר", "שתי", "צרעות", "הואי", "חדא", "דמשה", "וחדא", "דיהושע", "דמשה", "לא", "עבר", "דיהושע", "עבר"]
def paragraph11 : List String := ["ששה", "שבטים", "עלו", "לראש", "הר", "גריזים", "כו'", "מאי", "(יהושע", "ח,", "לג)", "והחציו", "אמר", "רב", "כהנא", "כדרך", "שחלוקין", "כאן", "כך", "חלוקין", "באבני", "אפוד"]

def words : List String := paragraph10 ++ paragraph11
abbrev crossed (p : Person) : Bool := decide (p = «joshua»)

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 1).take 1 = ["פפא"]) else
  if p = «moses» then decide ((words.drop 7).take 1 = ["דמשה"]) else
  if p = «joshua» then decide ((words.drop 9).take 1 = ["דיהושע"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 10).take 5 = ["דמשה", "לא", "עבר", "דיהושע", "עבר"]) ∧
    (crossed «joshua» = true ∧ crossed «moses» = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m j : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «moses» = true ∧
     inPassage «joshua» = true ∧
     (words.drop 3).take 7 = ["שתי", "צרעות", "הואי", "חדא", "דמשה", "וחדא", "דיהושע"]) ∧
    (m = 1 → j = 1 → m + j = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TwoHornets
