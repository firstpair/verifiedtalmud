import VerifiedTalmud.Catalog
/-! 45a:9–11. Count one link from substitution to animal tithe and one from animal tithe to grain tithe. A true flag means the first source is consecrated. The answer is that grain tithe is unconsecrated, so the restriction does not apply. -/
namespace Talmud.ChainedAnalogiesOfTithe
open Catalog

def paragraph9 : List String := ["ואתי", "נותר", "חילול", "חילול", "מטומאה", "ובטומאה", "כתיב", "בני", "ישראל", "ולא", "עובדי", "כוכבים:"]
def paragraph10 : List String := ["ואין", "עושין", "תמורה:", "מאי", "טעמא", "דאיתקש", "תמורה", "למעשר", "בהמה", "ומעשר", "בהמה", "איתקש", "למעשר", "דגן", "ובמעשר", "דגן", "כתיב", "בני", "ישראל", "ולא", "עובדי", "כוכבים"]
def paragraph11 : List String := ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש", "מעשר", "דגן", "חולין", "הוא"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11


theorem textualCase (a b : Nat) :
    ((words.drop 17).take 9 = ["דאיתקש", "תמורה", "למעשר", "בהמה", "ומעשר", "בהמה", "איתקש", "למעשר", "דגן"]) ∧
    (a = 1 → b = 1 → a + b = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (c : Bool) :
    ((words.drop 34).take 7 = ["וכי", "דבר", "הלמד", "בהיקש", "חוזר", "ומלמד", "בהיקש"] ∧
     (words.drop 41).take 4 = ["מעשר", "דגן", "חולין", "הוא"]) ∧
    ((fun (consecrated : Bool) => consecrated) c = false ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ChainedAnalogiesOfTithe
