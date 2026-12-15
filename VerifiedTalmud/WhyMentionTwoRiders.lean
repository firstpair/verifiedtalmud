import VerifiedTalmud.Catalog
/-! 8a:20–21. Track whether the clause is available as surplus evidence, assuming no further independent lesson. Test only the challenge to redundancy and leave acquisition on behalf of another unresolved. -/
namespace Talmud.WhyMentionTwoRiders
open Catalog

def paragraph20 : List String := ["אלא", "מהא", "היו", "שנים", "רוכבין", "על", "גבי", "בהמה", "הא", "תו", "למה", "לי", "אלא", "ממשנה", "יתירה", "שמע", "מינה", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו"]
def paragraph21 : List String := ["ודלמא", "הא", "קמשמע", "לן", "דרוכב", "נמי", "קני"]

def words : List String := paragraph20 ++ paragraph21
abbrev surplus (ridingKnown otherLesson : Bool) := ridingKnown && !otherLesson

theorem textualCase (r : Bool) :
    ((words.drop 12).take 10 = ["אלא", "ממשנה", "יתירה", "שמע", "מינה", "המגביה", "מציאה", "לחבירו", "קנה", "חבירו"]) ∧
    (surplus r false = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (o : Bool) :
    ((words.drop 22).take 7 = ["ודלמא", "הא", "קמשמע", "לן", "דרוכב", "נמי", "קני"]) ∧
    (surplus false o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.WhyMentionTwoRiders
