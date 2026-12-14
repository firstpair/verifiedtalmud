import VerifiedTalmud.Catalog
/-! 42a:9. A true flag means the student’s argument has substance. Abaye applies the limit to the case without substance. Two students differ in tenure exactly when their arguments differ in substance. -/
namespace Talmud.AdvocateStaysAbove
open Catalog

def words : List String := ["ואחר", "כך", "מכניסין", "כו':", "אותו", "היום", "ותו", "לא", "והתניא", "אם", "יש", "ממש", "בדבריו", "לא", "היה", "יורד", "משם", "לעולם", "ואם", "אין", "ממש", "בדבריו", "אין", "יורד", "כל", "היום", "כולו", "כדי", "שלא", "תהא", "עלייתו", "ירידה", "לו", "אמר", "אביי", "תרגומה", "אאם", "אין", "ממש", "בדבריו:"]

abbrev staysBeyondDay (substance : Bool) := substance

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 34).take 1 = ["אביי"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 9).take 9 = ["אם", "יש", "ממש", "בדבריו", "לא", "היה", "יורד", "משם", "לעולם"]) ∧
    (staysBeyondDay s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a b : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 33).take 7 = ["אמר", "אביי", "תרגומה", "אאם", "אין", "ממש", "בדבריו:"]) ∧
    (staysBeyondDay a ≠ staysBeyondDay b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AdvocateStaysAbove
