import VerifiedTalmud.Catalog
/-! 22b:4–7. Test a second woman’s vow against either the original commitment alone or its entire subsequent course. The proposed inference from the husband’s response matters only if the first obligation is later removed. The reply allows attachment to the original vow alone. The husband’s words may independently confirm his wife’s vow, blocking annulment unless the confirmation is released. -/
namespace Talmud.FollowingTheEntireNaziriteVow
open Catalog

def paragraph4 : List String := ["אמרה", "לה", "הריני", "נזירה", "בעיקביך", "מהו", "הריני", "בעיקביך", "בכולא", "מילתא", "ושריא", "או", "דלמא", "כמיקמי", "דליפר", "לה", "בעלה", "ואסירא"]
def paragraph5 : List String := ["ת\"ש", "האשה", "שנדרה", "בנזיר", "ושמע", "בעלה", "ואמר", "ואני", "אינו", "יכול", "להפר", "ואי", "סלקא", "דעתך", "כי", "אמר", "לה", "הריני", "בעיקביך", "בעיקרא", "קא", "מתפיס", "ליפר", "לה", "לדידה", "ולוקים", "דידיה"]
def paragraph6 : List String := ["אלא", "לאו", "ש\"מ", "בכולא", "דמילתא", "מתפיס", "והלכך", "הוא", "דלא", "מצי", "מיפר", "הא", "אשה", "דאמרה", "הריני", "בעיקביך", "היא", "נמי", "מותרת"]
def paragraph7 : List String := ["לא", "לעולם", "בעיקרא", "מתפיס", "והכא", "כיון", "דאמר", "לה", "ואני", "כאומר", "קיים", "ליכי", "דמי", "ואי", "מתשיל", "אהקמתו", "מצי", "מיפר", "ואי", "לא", "לא:"]

def words : List String := paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7
def follows (whole removed : Bool) := !(whole && removed)
def canAnnul (confirmed released : Bool) := !confirmed || released

theorem textualCase (r : Bool) :
    ((words.drop 2).take 3 = ["הריני", "נזירה", "בעיקביך"] ∧
     (words.drop 22).take 4 = ["ושמע", "בעלה", "ואמר", "ואני"] ∧
     (words.drop 48).take 3 = ["בכולא", "דמילתא", "מתפיס"] ∧
     (words.drop 61).take 3 = ["היא", "נמי", "מותרת"]) ∧
    (follows true r ≠ follows false r ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (c r : Bool) :
    ((words.drop 73).take 4 = ["כאומר", "קיים", "ליכי", "דמי"] ∧
     (words.drop 77).take 5 = ["ואי", "מתשיל", "אהקמתו", "מצי", "מיפר"]) ∧
    (canAnnul c r = false ↔ c = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

end Talmud.FollowingTheEntireNaziriteVow
