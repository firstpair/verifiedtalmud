import VerifiedTalmud.Catalog
/-! 84b:10–11. Track the distinction between limited and general prohibitions after only a limited example. Test the proposed explanation for repetition only. The text concludes that the enumeration allows omissions. -/
namespace Talmud.RepeatedExamplesAndScopeOfProhibitions
open Catalog

def paragraph10 : List String := ["והא", "קתני", "חלל", "שנשא", "כשרה", "וישראל", "שנשא", "בת", "ישראל", "ויש", "לו", "אח", "ממזר", "הא", "נמי", "לא", "מהדר", "מיתנא", "היא", "דאשמועינן", "לאו", "שאין", "שוה", "בכל", "וקמשמע", "לן", "לאו", "השוה", "בכל"]
def paragraph11 : List String := ["הא", "קתני", "ישראל", "שנשא", "ממזרת", "ויש", "לו", "אח", "ישראל", "(וממזר", "שנשא", "ממזרת", "ויש", "לו", "אח", "ישראל)", "אלא", "לאו", "שמע", "מינה", "תנא", "ושייר", "ש\"מ:"]

def words : List String := paragraph10 ++ paragraph11
abbrev newScope (limitedSeen generalSeen general : Bool) := if general then !generalSeen else !limitedSeen

theorem textualCase (g : Bool) :
    ((words.drop 20).take 9 = ["לאו", "שאין", "שוה", "בכל", "וקמשמע", "לן", "לאו", "השוה", "בכל"]) ∧
    (newScope true false g = true ↔ g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (g : Bool) :
    ((words.drop 31).take 7 = ["ישראל", "שנשא", "ממזרת", "ויש", "לו", "אח", "ישראל"] ∧
     (words.drop 47).take 5 = ["שמע", "מינה", "תנא", "ושייר", "ש\"מ:"]) ∧
    (newScope true true g = false ∧ newScope false false g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.RepeatedExamplesAndScopeOfProhibitions
