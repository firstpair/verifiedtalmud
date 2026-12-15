import VerifiedTalmud.Catalog
/-! 54b:6–7. Number Sunday zero. Five days earlier is two days forward modulo seven. Evaluate the proposed postponement. Restrict to one week and leave the dispute about calendar practice unresolved. -/
namespace Talmud.FridayFestivalAndSundayAtonement
open Catalog

def paragraph6 : List String := ["כי", "מקלעינן", "יום", "טוב", "ראשון", "בערב", "שבת", "מדחי", "דחינן", "ליה", "מאי", "טעמא", "כיון", "דאיקלע", "יו\"ט", "הראשון", "של", "חג", "להיות", "בע\"ש", "יוה\"כ", "אימת", "הוי", "בחד", "בשבת", "הלכך", "דחינן", "ליה"]
def paragraph7 : List String := ["ומי", "דחינן", "ליה", "והא", "תנן", "חלבי", "שבת", "קריבין", "ביוה\"כ"]

def words : List String := paragraph6 ++ paragraph7
abbrev atonementWeekday (festival : Nat) := (festival + 2) % 7

theorem textualCase  :
    ((words.drop 12).take 16 = ["כיון", "דאיקלע", "יו\"ט", "הראשון", "של", "חג", "להיות", "בע\"ש", "יוה\"כ", "אימת", "הוי", "בחד", "בשבת", "הלכך", "דחינן", "ליה"]) ∧
    (atonementWeekday 5 = 0 ∧ atonementWeekday 6 = 1) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d : Nat) :
    ((words.drop 28).take 9 = ["ומי", "דחינן", "ליה", "והא", "תנן", "חלבי", "שבת", "קריבין", "ביוה\"כ"]) ∧
    (d < 7 → (atonementWeekday d = 0 ↔ d = 5)) := by
  refine ⟨by decide, ?_⟩
  unfold atonementWeekday; omega

end Talmud.FridayFestivalAndSundayAtonement
