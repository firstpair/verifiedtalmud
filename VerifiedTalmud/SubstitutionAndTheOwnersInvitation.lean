import VerifiedTalmud.Catalog
/-! 9a:10–13. Track the proposed scope of liability, assuming an effective act. The extra prohibition addresses the wording that consecrates both, in addition to an attempted replacement. The invitation comes from the sacred animal’s owner. It removes only the obstacle on that side. Authority to effect substitution here does not amount to permission to violate the prohibition. -/
namespace Talmud.SubstitutionAndTheOwnersInvitation
open Catalog

def paragraph10 : List String := ["תנו", "רבנן", "לא", "יחליפנו", "בשל", "אחרים", "ולא", "ימיר", "אותו", "בשל", "עצמו", "ולכתוב", "לא", "יחליפנו", "ולא", "בעי", "לא", "ימיר", "אותו"]
def paragraph11 : List String := ["אי", "כתב", "הכי", "הוה", "אמינא", "תצא", "זו", "ותכנס", "זו", "הוא", "דתילקי", "אבל", "ממיר", "דתרווייהו", "קא", "מקדיש", "להו", "אימא", "לא", "לקי", "קא", "משמע", "לן"]
def paragraph12 : List String := ["האי", "בשל", "אחרים", "היכי", "דמי", "אי", "נימא", "בהמה", "דהקדש", "דידיה", "וחולין", "דעלמא", "מי", "מצי", "מקדיש", "(ויקרא", "כז,", "יד)", "איש", "כי", "יקדיש", "את", "ביתו", "קדש", "לה'", "אמר", "רחמנא", "מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו", "ואלא", "בהמה", "דהקדש", "דעלמא", "וחולין", "דידיה", "מי", "מתפיס", "בדבר", "שאינו", "שלו"]
def paragraph13 : List String := ["לעולם", "בבהמה", "דהקדש", "דעלמא", "וחולין", "דידיה", "כגון", "דאמר", "מריה", "דבהמה", "דהקדש", "כל", "הרוצה", "להמיר", "בבהמתו", "יבא", "וימיר"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
def warning (second keepBoth : Bool) := !keepBoth || second
def authority (ownOrdinary ownSacred invited : Bool) := ownOrdinary && (ownSacred || invited)

theorem textualCase (both : Bool) :
    ((words.drop 2).take 9 = ["לא", "יחליפנו", "בשל", "אחרים", "ולא", "ימיר", "אותו", "בשל", "עצמו"] ∧
     (words.drop 24).take 4 = ["תצא", "זו", "ותכנס", "זו"] ∧
     (words.drop 30).take 9 = ["אבל", "ממיר", "דתרווייהו", "קא", "מקדיש", "להו", "אימא", "לא", "לקי"]) ∧
    (warning true both = true ∧ (warning false both = false ↔ both = true)) := by
  refine ⟨by decide, ?_⟩
  cases both <;> decide

theorem consequence (ordinary sacred : Bool) :
    ((words.drop 52).take 5 = ["וחולין", "דעלמא", "מי", "מצי", "מקדיש"] ∧
     (words.drop 69).take 6 = ["מה", "ביתו", "ברשותו", "אף", "כל", "ברשותו"] ∧
     (words.drop 81).take 5 = ["מי", "מתפיס", "בדבר", "שאינו", "שלו"] ∧
     (words.drop 97).take 6 = ["כל", "הרוצה", "להמיר", "בבהמתו", "יבא", "וימיר"]) ∧
    (authority ordinary sacred true ≠ authority ordinary sacred false ↔ ordinary = true ∧ sacred = false) := by
  refine ⟨by decide, ?_⟩
  cases ordinary <;> cases sacred <;> decide

end Talmud.SubstitutionAndTheOwnersInvitation
