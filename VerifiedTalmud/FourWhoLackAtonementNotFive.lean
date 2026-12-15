import VerifiedTalmud.Catalog
/-! 2b:3–4. The flag says a convert is counted. The mishna counts four, against the five of Rabbi Eliezer ben Ya’akov, who is left unnamed because the catalog has two identical entries for him. The first flag says the person is a convert, the second that the blood of his offering was sprinkled. Until then he lacks atonement. -/
namespace Talmud.FourWhoLackAtonementNotFive
open Catalog

def paragraph3 : List String := ["תו", "הא", "דתנן", "ד'", "מחוסרי", "כפרה", "מניינא", "למה", "לי"]
def paragraph4 : List String := ["לאפוקי", "מדר'", "אליעזר", "בן", "יעקב", "דאמר", "ה'", "הוי", "דתניא", "ר'", "אליעזר", "בן", "יעקב", "אומר", "גר", "מחוסר", "כפרה", "עד", "שיזרק", "דם", "עליו", "אהכי", "תנא", "ד'"]

def words : List String := paragraph3 ++ paragraph4
abbrev tally (convertIncluded : Bool) : Nat := if convertIncluded then 5 else 4
abbrev mayEat (convert bloodSprinkled : Bool) : Bool := !convert || bloodSprinkled

theorem textualCase  :
    ((words.drop 3).take 6 = ["ד'", "מחוסרי", "כפרה", "מניינא", "למה", "לי"]) ∧
    (tally false = 4 ∧ tally true = 5) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (b : Bool) :
    ((words.drop 23).take 7 = ["גר", "מחוסר", "כפרה", "עד", "שיזרק", "דם", "עליו"]) ∧
    (mayEat true b = b) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.FourWhoLackAtonementNotFive
