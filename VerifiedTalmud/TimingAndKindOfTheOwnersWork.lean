import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 95b:9–10, 95b:11–12, 95b:13. In the response to Rava, hold the task constant and distinguish loosening soil ahead from plowing on the animal. Engagement at borrowing still separates the two clauses. The objection asks what is gained by the two clauses. Permitting a different task alters the proposed same-task test only in the first, timely case. Restrict attention to the same work with possible departure before the loss. Even the necessary endpoint test for Rav Hamnuna’s continuous service fails when the owner began with the borrower and then left. -/
namespace Talmud.TimingAndKindOfTheOwnersWork
open Catalog

def paragraph9 : List String := ["והא", "מדסיפא", "על", "גבה", "הוי", "רישא", "במלאכה", "אחרת", "דקתני", "סיפא", "שאלה", "ואח\"כ", "שאל", "בעליה", "שכרה", "ואח\"כ", "שכר", "בעליה", "עמה", "אע\"פ", "שהבעלים", "חורשין", "ע\"ג", "ומתה", "חייב"]
def paragraph10 : List String := ["אמרי", "רישא", "וסיפא", "באותה", "מלאכה", "ורישא", "רבותא", "קמ\"ל", "וסיפא", "רבותא", "קמ\"ל", "רישא", "רבותא", "קמ\"ל", "דאע\"ג", "דלאו", "על", "גבה", "אלא", "באותה", "מלאכה", "כיון", "דהוו", "בעלים", "בשעת", "שאילה", "פטור", "וסיפא", "רבותא", "קמ\"ל", "דאע\"ג", "דעל", "גבה", "כיון", "דלא", "היו", "בעלים", "בשעת", "שאילה", "חייב"]
def paragraph11 : List String := ["האי", "מאי", "אי", "אמרת", "בשלמא", "רישא", "במלאכה", "אחרת", "וסיפא", "באותה", "מלאכה", "היינו", "רבותא"]
def paragraph12 : List String := ["אלא", "אי", "אמרת", "רישא", "וסיפא", "באותה", "מלאכה", "מאי", "רבותא", "אידי", "ואידי", "באותה", "מלאכה", "הוי"]
def paragraph13 : List String := ["ועוד", "תניא", "ממשמע", "שנאמר", "(שמות", "כב,", "יד)", "אם", "בעליו", "עמו", "לא", "ישלם", "איני", "יודע", "שאם", "בעליו", "אין", "עמו", "שלם", "ישלם", "אלא", "מה", "ת\"ל", "(שמות", "כב,", "יג)", "בעליו", "אין", "עמו", "לומר", "לך", "היה", "עמו", "בשעת", "שאילה", "אין", "צריך", "להיות", "עמו", "בשעת", "שבורה", "ומתה", "היה", "עמו", "בשעת", "שבורה", "ומתה", "צריך", "להיות", "עמו", "בשעת", "שאילה"]
def context95bp6 : List String := ["אמר", "רב", "המנונא", "לעולם", "הוא", "חייב", "עד", "שתהא", "פרה", "וחורש", "בה", "חמור", "ומחמר", "אחריה", "ועד", "שיהו", "בעלים", "משעת", "שאילה", "עד", "שעת", "שבורה", "ומתה", "אלמא", "קסבר", "בעליו", "עמו", "אכולה", "מילתא", "משמע"]
def context95bp7 : List String := ["מתיב", "רבא", "שאלה", "ושאל", "בעליה", "עמה", "שכרה", "ושכר", "בעליה", "עמה", "שכרה", "ושאל", "בעליה", "עמה", "שאלה", "ושכר", "בעליה", "עמה", "אע\"פ", "שהבעלים", "עושין", "מלאכה", "במקום", "אחר", "ומתה", "פטור", "מאי", "לאו", "במלאכה", "אחרת"]
def context95bp8 : List String := ["לא", "באותה", "מלאכה", "אלא", "מאי", "מקום", "אחר", "דקא", "מרפי", "ואזיל", "קמה"]
def context95bp14 : List String := ["ותניא", "אידך", "ממשמע", "שנאמר", "בעליו", "אין", "עמו", "שלם", "ישלם", "איני", "יודע", "שאם", "בעליו", "עמו", "לא", "ישלם", "אלא", "מה", "ת\"ל", "אם", "בעליו", "עמו", "לומר", "לך", "כיון", "שיצאה", "מרשות", "משאיל", "שעה", "אחת", "בבעלים", "ומתה", "פטור", "תיובתא", "דרב", "המנונא", "תיובתא"]
def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13

def reading (atStart sameTask _onAnimal : Bool) := atStart && sameTask
def strict (atStart atLoss sameTask : Bool) := atStart && atLoss && sameTask
def timing (atStart _atLoss : Bool) := atStart

def inPassage (p : Person) : Bool :=
  if p = «rav-hamnuna-unspecified-bavli» then decide ((context95bp6.drop 0).take 3 = ["אמר", "רב", "המנונא"]) else
  if p = «rava» then decide ((context95bp7.drop 0).take 2 = ["מתיב", "רבא"]) else
  false

theorem twoClauses (early mounted : Bool) :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     inPassage «rava» = true ∧
     (context95bp8.drop 7).take 4 = ["דקא", "מרפי", "ואזיל", "קמה"] ∧
     (words.drop 19).take 6 = ["אע\"פ", "שהבעלים", "חורשין", "ע\"ג", "ומתה", "חייב"] ∧
     (words.drop 46).take 6 = ["כיון", "דהוו", "בעלים", "בשעת", "שאילה", "פטור"]) ∧
    (reading early true mounted = early ∧ reading true true false ≠ reading false true true) := by
  refine ⟨by decide, ?_⟩
  cases early <;> cases mounted <;> decide

theorem force (start mounted : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 70).take 6 = ["רישא", "במלאכה", "אחרת", "וסיפא", "באותה", "מלאכה"] ∧
     (words.drop 87).take 5 = ["אידי", "ואידי", "באותה", "מלאכה", "הוי"]) ∧
    (reading start false mounted ≠ reading start true mounted ↔ start = true) := by
  refine ⟨by decide, ?_⟩
  cases start <;> cases mounted <;> decide

theorem continuity (early late : Bool) :
    (inPassage «rav-hamnuna-unspecified-bavli» = true ∧
     (context95bp14.drop 33).take 4 = ["תיובתא", "דרב", "המנונא", "תיובתא"] ∧
     (words.drop 123).take 11 = ["היה", "עמו", "בשעת", "שאילה", "אין", "צריך", "להיות", "עמו", "בשעת", "שבורה", "ומתה"]) ∧
    (strict early late true ≠ timing early late ↔ early = true ∧ late = false) := by
  refine ⟨by decide, ?_⟩
  cases early <;> cases late <;> decide

end Talmud.TimingAndKindOfTheOwnersWork
