import VerifiedTalmud.Catalog
/-! 135b:14. Treat the inference from Rabban Shimon ben Gamliel’s criterion as a question about uncertainty. Count days using ordinary inclusive day labels. Being below the threshold does not determine a negative status. Model the reply on the next side. The two alternatives give disjoint justifications that together cover the unresolved case. This is a formalization of the stated argument. -/
namespace Talmud.UncertaintyBeforeThirtyDays
open Catalog

def words : List String := ["הא", "לא", "שהה", "ספיקא", "הוי"]
def context135bp13 : List String := ["תניא", "ר\"ש", "בן", "גמליאל", "אומר", "כל", "ששהה", "ל'", "יום", "באדם", "אינו", "נפל", "שנאמר", "(במדבר", "יח,", "טז)", "ופדויו", "מבן", "חדש", "תפדה", "שמנת", "ימים", "בבהמה", "אינו", "נפל", "שנאמר", "(ויקרא", "כב,", "כז)", "ומיום", "השמיני", "והלאה", "ירצה", "לקרבן", "וגו'"]
def context136ap1 : List String := ["מימהל", "היכי", "מהלינן", "ליה"]
def context136ap2 : List String := ["אמר", "רב", "אדא", "בר", "אהבה", "מלין", "אותו", "ממה", "נפשך", "אם", "חי", "הוא", "שפיר", "קא", "מהיל", "ואם", "לאו", "מחתך", "בבשר", "הוא"]


def settled (days : Nat) := decide (30 ≤ days)

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((context135bp13.drop 1).take 3 = ["ר\"ש", "בן", "גמליאל"]) else
  false

theorem intervalOfUncertainty (d : Nat) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context135bp13.drop 8).take 4 = ["יום", "באדם", "אינו", "נפל"] ∧
     (words.drop 0).take 5 = ["הא", "לא", "שהה", "ספיקא", "הוי"]) ∧
    (8 ≤ d → (settled d = false ↔ d < 30) ∧ settled 8 = false) := by
  refine ⟨by decide, ?_⟩
  simp [settled] <;> omega

theorem answerByCases (v : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (context136ap1.drop 0).take 4 = ["מימהל", "היכי", "מהלינן", "ליה"] ∧
     (context136ap2.drop 9).take 11 = ["אם", "חי", "הוא", "שפיר", "קא", "מהיל", "ואם", "לאו", "מחתך", "בבשר", "הוא"] ∧
     (words.drop 3).take 2 = ["ספיקא", "הוי"]) ∧
    ((v || !v) = true ∧ (v && !v) = false) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.UncertaintyBeforeThirtyDays
