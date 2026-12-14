import VerifiedTalmud.Catalog
/-! 41a:1. A true flag means the day falls on Shabbat. The meal may then be as large as Solomon’s in his time. Measure food in egg volumes. One is brought so that he does not enter Shabbat afflicted. -/
namespace Talmud.NinthOfAvAndShabbat
open Catalog

def words : List String := ["וכן", "ערב", "תשעה", "באב", "שחל", "להיות", "בשבת", "אוכל", "ושותה", "כל", "צרכו", "ומעלה", "על", "שולחנו", "אפילו", "כסעודת", "שלמה", "בשעתו", "חל", "להיות", "תשעה", "באב", "בערב", "שבת", "מביאין", "לו", "כביצה", "ואוכל", "כדי", "שלא", "יכנס", "לשבת", "כשהוא", "מעונה"]

abbrev eatsFully (onShabbat : Bool) := onShabbat

def inPassage (p : Person) : Bool :=
  if p = «king-solomon» then decide ((words.drop 16).take 1 = ["שלמה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «king-solomon» = true ∧
     (words.drop 7).take 11 = ["אוכל", "ושותה", "כל", "צרכו", "ומעלה", "על", "שולחנו", "אפילו", "כסעודת", "שלמה", "בשעתו"]) ∧
    (eatsFully s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (n : Nat) :
    (inPassage «king-solomon» = true ∧
     (words.drop 24).take 10 = ["מביאין", "לו", "כביצה", "ואוכל", "כדי", "שלא", "יכנס", "לשבת", "כשהוא", "מעונה"]) ∧
    (n = 1 → 0 < n) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.NinthOfAvAndShabbat
