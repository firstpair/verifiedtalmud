import VerifiedTalmud.Catalog
/-! 39a:4, 39a:7, 39a:16, 39a:21–22. Use the comparison of Jeremiah and Hosea to test the proposal of a conjunction against a reading where the stated oath suffices on its own. Compare a procedure that uses the speaker’s meaning with the stated rule that follows the court, illustrated afterward by Moses. Model refusal as ending the procedure in either case. Rabbi Elazar assigns the positive and negative clauses to different subjects according to repentance. The two assignments leave neither an uncovered case nor an overlap. For the comparison concerning other transgressions the qualification turns on both opportunity to object and failure to do so. Compare with attributing responsibility solely for silence. -/
namespace Talmud.TheWarningAndResponsibilityForOthers
open Catalog

def paragraph4 : List String := ["ואימא", "עד", "דעביד", "להו", "לכולהו", "לא", "ס\"ד", "דכתיב", "(ירמיהו", "כג,", "י)", "מפני", "אלה", "אבלה", "הארץ", "וכתיב", "(הושע", "ד,", "ג)", "על", "כן", "תאבל", "הארץ", "ואומלל", "כל", "יושב", "בה"]
def paragraph7 : List String := ["אם", "אמר", "איני", "נשבע", "פוטרין", "אותו", "מיד", "ואם", "אמר", "הריני", "נשבע", "העומדין", "שם", "אומרים", "זה", "לזה", "(במדבר", "טז,", "כו)", "סורו", "נא", "מעל", "אהלי", "האנשים", "הרשעים", "האלה", "וגו'", "וכשמשביעין", "אותו", "אומרים", "לו", "הוי", "יודע", "שלא", "על", "דעתך", "אנו", "משביעין", "אותך", "אלא", "על", "דעת", "המקום", "ועל", "דעת", "ב\"ד"]
def paragraph16 : List String := ["וכל", "עבירות", "שבתורה", "לא", "נאמר", "בהן", "לא", "ינקה", "והכתיב", "(שמות", "לד,", "ז)", "ונקה", "לא", "ינקה"]
def paragraph21 : List String := ["וכל", "עבירות", "שבתורה", "נפרעין", "ממנו", "וכאן", "ממנו", "ומכל", "העולם", "כולו", "(שנאמר", "אלה", "וכחש", "וכתיב", "על", "כן", "תאבל", "הארץ", "ואימא", "עד", "דעביד", "להו", "לכולהו", "לא", "ס\"ד", "דכתיב", "מפני", "אלה", "אבלה", "הארץ)"]
def paragraph22 : List String := ["וכל", "עבירות", "שבתורה", "מכל", "העולם", "לא", "והכתיב", "(ויקרא", "כו,", "לז)", "וכשלו", "איש", "באחיו", "איש", "בעון", "אחיו", "מלמד", "שכל", "ישראל", "ערבים", "זה", "בזה"]
def context39ap8 : List String := ["שכן", "מצינו", "במשה", "רבינו", "כשהשביע", "את", "ישראל", "אמר", "להן", "דעו", "שלא", "על", "דעתכם", "אני", "משביע", "אתכם", "אלא", "על", "דעת", "המקום", "ועל", "דעתי", "שנאמר", "(דברים", "כט,", "יג)", "ולא", "אתכם", "לבדכם", "וגו'"]
def context39ap17 : List String := ["ההוא", "מיבעי", "ליה", "לכדרבי", "אלעזר", "דתניא", "רבי", "אלעזר", "אומר", "אי", "אפשר", "לומר", "ונקה", "שכבר", "נאמר", "לא", "ינקה", "א\"א", "לומר", "לא", "ינקה", "שכבר", "נאמר", "ונקה", "הא", "כיצד", "מנקה", "הוא", "לשבים", "ואינו", "מנקה", "לשאינן", "שבים"]
def context39bp1 : List String := ["התם", "שיש", "בידם", "למחות", "ולא", "מיחו"]
def words : List String := paragraph4 ++ paragraph7 ++ paragraph16 ++ paragraph21 ++ paragraph22

def shared (canProtest didProtest : Bool) := canProtest && !didProtest

def inPassage (p : Person) : Bool :=
  if p = «jeremiah» then decide ((words.drop 8).take 3 = ["(ירמיהו", "כג,", "י)"]) else
  if p = «hoshea-(the-prophet)» then decide ((words.drop 16).take 3 = ["(הושע", "ד,", "ג)"]) else
  if p = «moses» then decide ((context39ap8.drop 2).take 2 = ["במשה", "רבינו"]) else
  if p = «rabbi-elazar-b-shamua» then decide ((context39ap17.drop 6).take 3 = ["רבי", "אלעזר", "אומר"]) else
  false

theorem singleGround (o rest : Bool) :
    (inPassage «jeremiah» = true ∧
     inPassage «hoshea-(the-prophet)» = true ∧
     (words.drop 11).take 4 = ["מפני", "אלה", "אבלה", "הארץ"] ∧
     (words.drop 19).take 4 = ["על", "כן", "תאבל", "הארץ"]) ∧
    ((o && rest) ≠ o ↔ o = true ∧ rest = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases rest <;> decide

theorem decisionPoint (proceed personal court : Bool) :
    (inPassage «moses» = true ∧
     (words.drop 27).take 7 = ["אם", "אמר", "איני", "נשבע", "פוטרין", "אותו", "מיד"] ∧
     (words.drop 60).take 6 = ["שלא", "על", "דעתך", "אנו", "משביעין", "אותך"]) ∧
    ((proceed && personal) ≠ (proceed && court) ↔ proceed = true ∧ personal ≠ court) := by
  refine ⟨by decide, ?_⟩
  cases proceed <;> cases personal <;> cases court <;> decide

theorem twoClauses (repents : Bool) :
    (inPassage «rabbi-elazar-b-shamua» = true ∧
     (context39ap17.drop 26).take 7 = ["מנקה", "הוא", "לשבים", "ואינו", "מנקה", "לשאינן", "שבים"] ∧
     (words.drop 81).take 7 = ["והכתיב", "(שמות", "לד,", "ז)", "ונקה", "לא", "ינקה"]) ∧
    ((repents || !repents) = true ∧ (repents && !repents) = false) := by
  refine ⟨by decide, ?_⟩
  cases repents <;> decide

theorem protestCondition (c d : Bool) :
    ((context39bp1.drop 0).take 6 = ["התם", "שיש", "בידם", "למחות", "ולא", "מיחו"] ∧
     (words.drop 93).take 5 = ["וכאן", "ממנו", "ומכל", "העולם", "כולו"] ∧
     (words.drop 134).take 6 = ["מלמד", "שכל", "ישראל", "ערבים", "זה", "בזה"]) ∧
    (shared c d ≠ !d ↔ c = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases d <;> decide

end Talmud.TheWarningAndResponsibilityForOthers
