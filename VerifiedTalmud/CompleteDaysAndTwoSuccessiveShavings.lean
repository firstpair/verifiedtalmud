import VerifiedTalmud.Catalog
/-! 5b:7–8. Count only days completed before the current day. This is the explicit whole-days interpretation. Evaluate the first two scheduled dates and their spacing on the thirty-day schedule. -/
namespace Talmud.CompleteDaysAndTwoSuccessiveShavings
open Catalog

def paragraph7 : List String := ["תנן", "הריני", "נזיר", "שלשים", "יום", "אם", "גילח", "יום", "ל'", "לא", "יצא", "באומר", "שלימין"]
def paragraph8 : List String := ["תנן", "מי", "שנזר", "ב'", "נזירות", "מגלח", "את", "הראשונה", "יום", "ל'", "ואחד", "והשניה", "ליום", "ששים", "ואחד", "בשלמא", "לרב", "מתנא", "ניחא"]

def words : List String := paragraph7 ++ paragraph8
abbrev completed (day : Nat) := day - 1
abbrev shaveDay (term : Nat) := 30 * term + 1

def inPassage (p : Person) : Bool :=
  if p = «rav-matenah» then decide ((words.drop 29).take 2 = ["לרב", "מתנא"]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 11).take 2 = ["באומר", "שלימין"]) ∧
    (30 ≤ completed d ↔ 31 ≤ d) := by
  refine ⟨by decide, ?_⟩
  unfold completed
  omega

theorem consequence (n : Nat) :
    (inPassage «rav-matenah» = true ∧
     (words.drop 18).take 10 = ["מגלח", "את", "הראשונה", "יום", "ל'", "ואחד", "והשניה", "ליום", "ששים", "ואחד"] ∧
     (words.drop 28).take 4 = ["בשלמא", "לרב", "מתנא", "ניחא"]) ∧
    (shaveDay 1 = 31 ∧ shaveDay 2 = 61 ∧ shaveDay (n+1) = shaveDay n + 30) := by
  refine ⟨by decide, ?_⟩
  unfold shaveDay
  omega

end Talmud.CompleteDaysAndTwoSuccessiveShavings
