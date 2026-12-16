import VerifiedTalmud.Catalog
/-! 13a:11. The school of Eliyahu describes extensive Mishna study, reading Scripture and serving scholars. The widow repeats these premises across the page break. The question completed on 13b contrasts the promised length of days with half a lifetime. The inequality formalizes her difficulty without asserting a general rule about longevity. -/
namespace Talmud.TheWidowsQuestionAboutLengthOfDays
open Catalog

def words : List String := ["תני", "דבי", "אליהו", "מעשה", "בתלמיד", "א'", "ששנה", "הרבה", "וקרא", "הרבה", "ושימש", "תלמידי", "חכמים", "הרבה", "ומת", "בחצי", "ימיו", "והיתה", "אשתו", "נוטלת", "תפיליו", "ומחזרתם", "בבתי", "כנסיות", "ובבתי", "מדרשות", "ואמרה", "להם", "כתיב", "בתורה", "(דברים", "ל,", "כ)", "כי", "הוא", "חייך", "ואורך", "ימיך", "בעלי", "ששנה", "הרבה", "וקרא", "הרבה"]

abbrev studies832 (mishna scripture service : Bool) := mishna && scripture && service

def inPassage (p : Person) : Bool :=
  if p = «elijah» then decide ((words.drop 2).take 1 = ["אליהו"]) else
  false

theorem textualCase (m s t : Bool) :
    (inPassage «elijah» = true ∧
     (words.drop 0).take 14 = ["תני", "דבי", "אליהו", "מעשה", "בתלמיד", "א'", "ששנה", "הרבה", "וקרא", "הרבה", "ושימש", "תלמידי", "חכמים", "הרבה"]) ∧
    (studies832 m s t = true ↔ m = true ∧ s = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases s <;> cases t <;> decide

theorem consequence (lived expected : Nat) :
    (inPassage «elijah» = true ∧
     (words.drop 14).take 3 = ["ומת", "בחצי", "ימיו"] ∧
     (words.drop 33).take 5 = ["כי", "הוא", "חייך", "ואורך", "ימיך"]) ∧
    (0 < lived → expected = 2 * lived → ¬ expected ≤ lived) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.TheWidowsQuestionAboutLengthOfDays
