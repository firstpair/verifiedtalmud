import VerifiedTalmud.Catalog
/-! 13a:36–37. The first flag says the verse comes before “these words”, the second that the view is Rabbi Eliezer’s; he requires intent only up to there. The flag says the reply is addressed to Rabbi Eliezer; Rabbi Akiva answers him from the verse. -/
namespace Talmud.IntentUntilTheseWords
open Catalog

def paragraph36 : List String := ["ת\"ר", "והיו", "שלא", "יקרא", "למפרע", "הדברים", "על", "לבבך", "יכול", "תהא", "כל", "הפרשה", "צריכה", "כוונה", "תלמוד", "לומר", "האלה", "עד", "כאן", "צריכה", "כוונה", "מכאן", "ואילך", "אין", "צריכה", "כוונה", "דברי", "ר'", "אליעזר"]
def paragraph37 : List String := ["א\"ל", "רבי", "עקיבא", "הרי", "הוא", "אומר"]

def words : List String := paragraph36 ++ paragraph37
abbrev needsIntent (beforeHaEleh : Bool) (eliezer : Bool) : Bool := !eliezer || beforeHaEleh
abbrev answers (p : Person) (toEliezer : Bool) : Bool := decide (p = «rabbi-akiva») && toEliezer

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 28).take 1 = ["אליעזר"]) else
  if p = «rabbi-akiva» then decide ((words.drop 30).take 2 = ["רבי", "עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 17).take 9 = ["עד", "כאן", "צריכה", "כוונה", "מכאן", "ואילך", "אין", "צריכה", "כוונה"]) ∧
    (needsIntent a true = a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (b : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 30).take 5 = ["רבי", "עקיבא", "הרי", "הוא", "אומר"]) ∧
    (answers «rabbi-akiva» b = b ∧ answers «rabbi-eliezer-b-hyrcanus» b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.IntentUntilTheseWords
