import VerifiedTalmud.Catalog
/-! 108b:1–2, 108b:6. For a contest confined to a son, father and brother, assume the brother survives. Number them in that order. The teaching order highlights the father’s precedence over the brother. A son stands in for designation and ancestral land, a brother for levirate marriage. The reply after the page break derives the field example from the very exclusion of levirate marriage being defended. -/
namespace Talmud.FatherBeforeBrothers
open Catalog

def paragraph1 : List String := ["ועוד", "כדכתיב", "(במדבר", "כז,", "ח)", "איש", "כי", "ימות", "ובן", "אין", "לו"]
def paragraph2 : List String := ["ותנא", "איידי", "דאתיא", "ליה", "מדרשא", "חביבא", "ליה"]
def paragraph6 : List String := ["טעמא", "דאיכא", "האי", "פירכא", "הא", "לאו", "הכי", "הוה", "אמינא", "אח", "עדיף", "תיפוק", "ליה"]
def context108bp3 : List String := ["ומאי", "דרשא", "דתניא", "שארו", "זה", "האב", "מלמד", "שהאב", "קודם", "לאחין", "יכול", "יהא", "קודם", "לבן", "ת\"ל", "(במדבר", "כז,", "יא)", "הקרוב", "קרוב", "קרוב", "קודם"]
def context108bp4 : List String := ["ומה", "ראית", "לרבות", "את", "הבן", "ולהוציא", "את", "האח", "מרבה", "אני", "את", "הבן", "שכן", "קם", "תחת", "אביו", "ליעדה", "ולשדה", "אחוזה"]
def context108bp5 : List String := ["אדרבה", "מרבה", "אני", "את", "האח", "שכן", "קם", "תחת", "אחיו", "ליבום", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן", "הא", "במקום", "שיש", "בן", "אין", "יבום"]
def context109ap1 : List String := ["דהכא", "תרתי", "והכא", "חדא"]
def context109ap2 : List String := ["שדה", "אחוזה", "גופה", "מהאי", "טעמא", "הוא", "דקא", "קיימא", "ליה", "לתנא", "כלום", "יש", "יבום", "אלא", "במקום", "שאין", "בן", "הא", "יש", "בן", "אין", "יבום"]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph6

def rank (son father : Bool) : Nat := if son then 1 else if father then 2 else 3
def independentExamples (fieldDepends : Bool) : Nat := if fieldDepends then 1 else 2

theorem priority (father : Bool) :
    ((context108bp3.drop 7).take 3 = ["שהאב", "קודם", "לאחין"] ∧
     (words.drop 5).take 6 = ["איש", "כי", "ימות", "ובן", "אין", "לו"] ∧
     (words.drop 11).take 7 = ["ותנא", "איידי", "דאתיא", "ליה", "מדרשא", "חביבא", "ליה"]) ∧
    (rank true father = 1 ∧ rank false true = 2 ∧ rank false false = 3) := by
  refine ⟨by decide, ?_⟩
  cases father <;> decide

theorem dependentAnalogy (depends : Bool) :
    ((context108bp4.drop 16).take 3 = ["ליעדה", "ולשדה", "אחוזה"] ∧
     (context108bp5.drop 17).take 6 = ["הא", "במקום", "שיש", "בן", "אין", "יבום"] ∧
     (context109ap1.drop 0).take 4 = ["דהכא", "תרתי", "והכא", "חדא"] ∧
     (context109ap2.drop 0).take 5 = ["שדה", "אחוזה", "גופה", "מהאי", "טעמא"] ∧
     (words.drop 22).take 9 = ["הא", "לאו", "הכי", "הוה", "אמינא", "אח", "עדיף", "תיפוק", "ליה"]) ∧
    ((1 < independentExamples depends ↔ depends = false)) := by
  refine ⟨by decide, ?_⟩
  cases depends <;> decide

end Talmud.FatherBeforeBrothers
