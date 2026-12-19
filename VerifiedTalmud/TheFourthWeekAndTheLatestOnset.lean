import VerifiedTalmud.Catalog
/-! 29b:3–9. This is the calendar in the baraita. Allow two weeks followed by seven days, counting the arrival as day one. The objection about the fourth week depends on a recent birth. The reply allows an earlier birth that shifts the boundary. Count the onset inclusively. Day 28 itself remains possible and gives day 34 as the last day, hence the eve of 35. The separate proposal for day 21 meets Rabbi Shimon’s concern about later uncertainty and the stated evening observation. -/
namespace Talmud.TheFourthWeekAndTheLatestOnset
open Catalog

def paragraph3 : List String := ["בשלמא", "שבוע", "ראשון", "לא", "משמשת", "אימר", "יולדת", "זכר", "היא", "שבוע", "שני", "אימר", "יולדת", "נקבה", "היא"]
def paragraph4 : List String := ["שבוע", "שלישי", "אימר", "יולדת", "נקבה", "בזוב", "היא"]
def paragraph5 : List String := ["אלא", "שבוע", "רביעי", "אע\"ג", "דקא", "חזיא", "דם", "תשמש", "דהא", "דם", "טהור", "הוא", "לאו", "משום", "דלא", "אזלינן", "בתר", "רובא"]
def paragraph6 : List String := ["אלא", "מאי", "לא", "ידענא", "מאי", "תיובתא", "אימר", "הרחיקה", "לידתה"]
def paragraph7 : List String := ["הך", "שבוע", "חמישי", "דטהור", "הוא", "תשמש"]
def paragraph8 : List String := ["הך", "שבוע", "רביעי", "כל", "יומא", "ויומא", "מספקין", "בסוף", "לידה", "ובתחלת", "נדה", "ועשרין", "ותמניא", "גופיה", "אימר", "תחלת", "נדה", "היא", "ובעיא", "למיתב", "שבעה", "לנדתה"]
def paragraph9 : List String := ["בעשרים", "וחד", "תשמש"]

def words : List String := paragraph3 ++ paragraph4 ++ paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9
def context29bp1 : List String := ["אשה", "שיצתה", "מלאה", "ובאה", "ריקנית", "והביאה", "לפנינו", "שלשה", "שבועין", "טהורין", "ועשרה", "שבועות", "אחד", "טמא", "ואחד", "טהור"]
def context29bp10 : List String := ["רבי", "שמעון", "היא", "דאמר", "אסור", "לעשות", "כן", "שמא", "תבא", "לידי", "ספק", "לאורתא", "תשמש", "כשראתה", "בערב"]
def ends (first len : Nat) := first + len - 1
def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context29bp10.drop 0).take 2 = ["רבי", "שמעון"]) else
  false

theorem textualCase (d e : Nat) :
    ((words.drop 5).take 4 = ["אימר", "יולדת", "זכר", "היא"] ∧
     (words.drop 17).take 5 = ["אימר", "יולדת", "נקבה", "בזוב", "היא"] ∧
     (words.drop 22).take 3 = ["אלא", "שבוע", "רביעי"] ∧
     (words.drop 46).take 3 = ["אימר", "הרחיקה", "לידתה"]) ∧
    (((context29bp1.drop 7).take 9 = ["שלשה", "שבועין", "טהורין", "ועשרה", "שבועות", "אחד", "טמא", "ואחד", "טהור"]) ∧ (ends 1 (14 + 7) = 21 ∧ (d < e → ends 1 d ≤ ends 1 e))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold ends
  omega

theorem consequence (d : Nat) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 49).take 3 = ["הך", "שבוע", "חמישי"] ∧
     (words.drop 66).take 3 = ["ועשרין", "ותמניא", "גופיה"] ∧
     (words.drop 77).take 3 = ["בעשרים", "וחד", "תשמש"]) ∧
    (((context29bp1.drop 7).take 9 = ["שלשה", "שבועין", "טהורין", "ועשרה", "שבועות", "אחד", "טמא", "ואחד", "טהור"] ∧ (context29bp10.drop 13).take 2 = ["כשראתה", "בערב"]) ∧ (22 ≤ d → d ≤ 28 → ends d 7 ≤ 34 ∧ (ends d 7 = 34 ↔ d = 28))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold ends
  omega

end Talmud.TheFourthWeekAndTheLatestOnset
