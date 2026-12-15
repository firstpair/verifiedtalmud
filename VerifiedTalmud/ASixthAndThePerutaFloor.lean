import VerifiedTalmud.Catalog
/-! 55a:9–11. Use one common unit of account. This calculation concerns the ratio alone. Use the aligned explanation of one issar as eight perutot. Examine exact sixths only. -/
namespace Talmud.ASixthAndThePerutaFloor
open Catalog

def paragraph9 : List String := ["גמ׳", "תנינא", "חדא", "זימנא", "האונאה", "ארבעה", "כסף", "מעשרים", "וארבעה", "כסף", "לסלע", "שתות", "למקח", "הטענה", "שתי", "כסף", "וההודאה", "שוה", "פרוטה", "אצטריכא", "ליה"]
def paragraph10 : List String := ["הא", "נמי", "תנינא", "שבועת", "הדיינין", "הטענה", "שתי", "כסף", "וההודאה", "שוה", "פרוטה", "סיפא", "אצטריכא", "ליה", "דקתני", "חמש", "פרוטות", "הן:"]
def paragraph11 : List String := ["חמש", "פרוטות", "הן", "וכו':", "וליתני", "נמי", "האונאה", "פרוטה", "אמר", "רב", "כהנא", "זאת", "אומרת", "אין", "אונאה", "לפרוטות"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
abbrev qualifies (difference price : Nat) := 6 * difference = price ∧ 8 ≤ difference

theorem textualCase (u : Nat) :
    ((words.drop 4).take 9 = ["האונאה", "ארבעה", "כסף", "מעשרים", "וארבעה", "כסף", "לסלע", "שתות", "למקח"]) ∧
    (6 * (4*u) = 24*u) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d : Nat) :
    ((words.drop 36).take 3 = ["חמש", "פרוטות", "הן:"] ∧
     (words.drop 43).take 4 = ["וליתני", "נמי", "האונאה", "פרוטה"] ∧
     (words.drop 52).take 3 = ["אין", "אונאה", "לפרוטות"]) ∧
    (¬ qualifies d (6*d) ↔ d < 8) := by
  refine ⟨by decide, ?_⟩
  unfold qualifies; omega

end Talmud.ASixthAndThePerutaFloor
