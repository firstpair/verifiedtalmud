import VerifiedTalmud.Catalog
/-! 31a:21–23. Compare compensation for loading and unloading. The distress and loss argument is a separate proposed distinction. Use his unpaid treatment of both acts in the discussion of identifying the verses. -/
namespace Talmud.UnloadingAndTheTwoReasonsForSeparateVerses
open Catalog

def paragraph21 : List String := ["ולמה", "ליה", "למכתב", "פריקה", "ולמה", "ליה", "למיכתב", "טעינה", "צריכי", "דאי", "כתב", "רחמנא", "פריקה", "הוה", "אמינא", "משום", "דאיכא", "צער", "בעלי", "חיים", "ואיכא", "חסרון", "כיס", "אבל", "טעינה", "דלאו", "צער", "בעלי", "חיים", "איכא", "ולא", "חסרון", "כיס", "איכא", "אימא", "לא"]
def paragraph22 : List String := ["ואי", "אשמעינן", "טעינה", "משום", "דבשכר", "אבל", "פריקה", "דבחנם", "אימא", "לא", "צריכא"]
def paragraph23 : List String := ["ולר\"ש", "דאמר", "אף", "טעינה", "בחנם", "מאי", "איכא", "למימר", "לר\"ש", "לא", "מסיימי", "קראי"]

def words : List String := paragraph21 ++ paragraph22 ++ paragraph23
abbrev paid (shimon loading : Bool) := loading && !shimon
abbrev speaker := «shimon-bar-yochai»

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 47).take 1 = ["ולר\"ש"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 15).take 8 = ["משום", "דאיכא", "צער", "בעלי", "חיים", "ואיכא", "חסרון", "כיס"] ∧
     (words.drop 39).take 5 = ["משום", "דבשכר", "אבל", "פריקה", "דבחנם"]) ∧
    (paid s true ≠ paid s false ↔ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (l : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 47).take 5 = ["ולר\"ש", "דאמר", "אף", "טעינה", "בחנם"] ∧
     (words.drop 55).take 4 = ["לר\"ש", "לא", "מסיימי", "קראי"]) ∧
    (speaker = «shimon-bar-yochai» ∧ paid true l = paid true (!l)) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.UnloadingAndTheTwoReasonsForSeparateVerses
