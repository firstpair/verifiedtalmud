import VerifiedTalmud.Catalog
/-! 30a:6. The first flag records the eve of the Ninth of Av; the second that he will eat another meal afterwards. Then meat and wine are forbidden. -/
namespace Talmud.MeatAndWineBeforeTheNinthOfAv
open Catalog

def words : List String := ["תניא", "כלישנא", "קמא", "תניא", "כלישנא", "בתרא", "תניא", "כלישנא", "בתרא", "הסועד", "ערב", "תשעה", "באב", "אם", "עתיד", "לסעוד", "סעודה", "אחרת", "מותר", "לאכול", "בשר", "ולשתות", "יין", "ואם", "לאו", "אסור", "לאכול", "בשר", "ולשתות", "יין"]

abbrev meatPermitted (eveOfNinth anotherMealLater : Bool) := !eveOfNinth || anotherMealLater

theorem textualCase (l : Bool) :
    ((words.drop 13).take 8 = ["אם", "עתיד", "לסעוד", "סעודה", "אחרת", "מותר", "לאכול", "בשר"]) ∧
    (meatPermitted true true = true ∧ meatPermitted false l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (e : Bool) :
    ((words.drop 23).take 7 = ["ואם", "לאו", "אסור", "לאכול", "בשר", "ולשתות", "יין"]) ∧
    (meatPermitted e false = !e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.MeatAndWineBeforeTheNinthOfAv
