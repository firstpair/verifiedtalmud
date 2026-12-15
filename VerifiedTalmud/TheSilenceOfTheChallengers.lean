import VerifiedTalmud.Catalog
/-! 154b:1–4. The party outside possession challenges. Assume for the initial argument that inspection could yield reliable evidence. Model the evidentiary objection as defeating the proposed payment reply independently of the dignity issue. -/
namespace Talmud.TheSilenceOfTheChallengers
open Catalog

def paragraph1 : List String := ["בשלמא", "לדידי", "דאמינא", "ראיה", "בעדים", "כיון", "דאמר", "ללקוחות", "אייתו", "עדים", "ולא", "אשכחו", "היינו", "דקא", "אתו", "ואמרו", "ליה", "מהו", "לבודקו", "אלא", "לדידך", "דאמרת", "ראיה", "בקיום", "השטר", "למה", "להו", "לבודקו", "לקיימו", "שטרייהו", "ולוקמו", "בנכסי"]
def paragraph2 : List String := ["מי", "סברת", "נכסי", "בחזקת", "בני", "משפחה", "קיימי", "וקא", "אתו", "לקוחות", "ומערערי", "נכסי", "בחזקת", "לקוחות", "קיימי", "וקא", "אתו", "בני", "משפחה", "וקא", "מערערי"]
def paragraph3 : List String := ["הכי", "נמי", "מסתברא", "מדקאמר", "להו", "אי", "אתם", "רשאים", "לנוולו", "ואישתיקו", "אי", "אמרת", "בשלמא", "בני", "משפחה", "קא", "מערערי", "משום", "הכי", "אישתיקו", "אלא", "אי", "אמרת", "לקוחות", "קא", "מערערי", "אמאי", "שתקי", "לימרו", "ליה", "אנן", "זוזי", "יהבינן", "ליה", "לינוול", "ולינוול"]
def paragraph4 : List String := ["אי", "משום", "הא", "לא", "איריא", "הכי", "קאמר", "להו", "חדא", "דאי", "אתם", "רשאים", "לנוולו", "ועוד", "וכי", "תימרו", "זוזי", "שקל", "לינוול", "ולינוול", "סימנים", "עשויין", "להשתנות", "לאחר", "מיתה"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph3 ++ paragraph4
abbrev buyersChallenge (familyHolds : Bool) := familyHolds
abbrev paymentReply (familyHolds signsStable : Bool) := buyersChallenge familyHolds && signsStable

theorem textualCase (f : Bool) :
    ((words.drop 43).take 10 = ["נכסי", "בחזקת", "לקוחות", "קיימי", "וקא", "אתו", "בני", "משפחה", "וקא", "מערערי"] ∧
     (words.drop 81).take 6 = ["לימרו", "ליה", "אנן", "זוזי", "יהבינן", "ליה"]) ∧
    (paymentReply f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f : Bool) :
    ((words.drop 103).take 11 = ["וכי", "תימרו", "זוזי", "שקל", "לינוול", "ולינוול", "סימנים", "עשויין", "להשתנות", "לאחר", "מיתה"]) ∧
    (paymentReply f false = paymentReply (!f) false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheSilenceOfTheChallengers
