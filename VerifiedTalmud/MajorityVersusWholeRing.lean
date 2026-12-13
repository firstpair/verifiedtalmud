import VerifiedTalmud.Catalog
/-! 19a:8. Rav Huna reports Rav Asi’s example. Two thirds in the designated region meet Rabbi Yose son of Rabbi Yehuda’s majority test, while the remaining third defeats the complete-coverage test. When measured in the same units, the majority rule alone accepts exactly the cases with a positive outside portion smaller than the inside portion. -/
namespace Talmud.MajorityVersusWholeRing
open Catalog

def words : List String := ["אמר", "רב", "הונא", "אמר", "רב", "אסי", "מחלוקת", "בששחט", "שני", "שליש", "והגרים", "שליש", "דרבנן", "סברי", "כולה", "שחיטה", "בעינן", "בטבעת", "גדולה", "ורבי", "יוסי", "ברבי", "יהודה", "סבר", "רובו", "ככולו"]

def majority (inside outside : Nat) := outside < inside
def complete (inside outside : Nat) := outside = 0 ∧ 0 < inside

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 1).take 2 = ["רב", "הונא"]) else
  if p = «rav-assi» then decide ((words.drop 4).take 2 = ["רב", "אסי"]) else
  if p = «rabbi-yose-b-yehudah» then decide ((words.drop 20).take 3 = ["יוסי", "ברבי", "יהודה"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 7).take 5 = ["בששחט", "שני", "שליש", "והגרים", "שליש"] ∧
     (words.drop 24).take 2 = ["רובו", "ככולו"]) ∧
    (0 < n → majority (2*n) n ∧ ¬ complete (2*n) n) := by
  refine ⟨by decide, ?_⟩
  unfold majority complete
  omega

theorem consequence (i o : Nat) :
    (inPassage «rav-huna» = true ∧
     inPassage «rav-assi» = true ∧
     inPassage «rabbi-yose-b-yehudah» = true ∧
     (words.drop 12).take 7 = ["דרבנן", "סברי", "כולה", "שחיטה", "בעינן", "בטבעת", "גדולה"] ∧
     (words.drop 24).take 2 = ["רובו", "ככולו"]) ∧
    ((majority i o ∧ ¬ complete i o) ↔ 0 < o ∧ o < i) := by
  refine ⟨by decide, ?_⟩
  unfold majority complete
  omega

end Talmud.MajorityVersusWholeRing
