import VerifiedTalmud.Catalog
/-! 22b:11–13. One third of the lashes on the chest and two thirds on the back; for any count divisible by three the parts add up to the whole. The first flag marks Rabbi Yehuda’s view, the second soiling with excrement; for the first tanna either kind exempts, for Rabbi Yehuda a man is exempt only by excrement. -/
namespace Talmud.ThirdBeforeTwoThirdsBehind
open Catalog

def paragraph11 : List String := ["ומכה", "אותו", "שליש", "מלפניו", "ושתי", "ידות", "מלאחריו", "ואינו", "מכה", "אותו", "לא", "עומד", "ולא", "יושב", "אלא", "מוטה", "שנאמר", "(דברים", "כה,", "ב)", "והפילו", "השופט"]
def paragraph12 : List String := ["והמכה", "מכה", "בידו", "אחת", "בכל", "כחו", "והקורא", "קורא", "(דברים", "כח,", "נח)", "אם", "לא", "תשמור", "לעשות", "וגו'", "והפלא", "ה'", "את", "מכותך", "ואת", "מכות", "וגו'", "וחוזר", "לתחלת", "המקרא", "(דברים", "כט,", "ח)", "ושמרתם", "את", "דברי", "הברית", "הזאת", "וגו'", "וחותם", "(תהלים", "עח,", "לח)", "והוא", "רחום", "יכפר", "עון", "וגו'", "וחוזר", "לתחלת", "המקרא"]
def paragraph13 : List String := ["ואם", "מת", "תחת", "ידו", "פטור", "הוסיף", "לו", "עוד", "רצועה", "אחת", "ומת", "הרי", "זה", "גולה", "על", "ידו", "נתקלקל", "בין", "בריעי", "בין", "במים", "פטור", "רבי", "יהודה", "אומר", "האיש", "בריעי", "והאשה", "במים:"]

def words : List String := paragraph11 ++ paragraph12 ++ paragraph13
abbrev frontLashes (total : Nat) : Nat := total / 3
abbrev backLashes (total : Nat) : Nat := 2 * (total / 3)
abbrev manExempt (followsYehuda withExcrement : Bool) := !followsYehuda || withExcrement

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 91).take 3 = ["רבי", "יהודה", "אומר"]) else
  false

theorem textualCase (n : Nat) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 7 = ["ומכה", "אותו", "שליש", "מלפניו", "ושתי", "ידות", "מלאחריו"]) ∧
    (frontLashes (3 * n) + backLashes (3 * n) = 3 * n) := by
  refine ⟨by decide, ?_⟩
  unfold frontLashes backLashes
  omega

theorem consequence (e : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 91).take 7 = ["רבי", "יהודה", "אומר", "האיש", "בריעי", "והאשה", "במים:"]) ∧
    (manExempt true e = e) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.ThirdBeforeTwoThirdsBehind
