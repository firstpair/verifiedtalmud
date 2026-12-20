import VerifiedTalmud.Catalog
import VerifiedTalmud.CompelledEatingAndMusic
/-! 28b:5–7, 28b:12–13, 28b:14, 28b:25. Compare mistaking the sound for a donkey and producing a bark-like sound. Under the proposed reading of Rava, an actual recognized blast is still needed even with no purpose requirement. In reply to Rav Shemen bar Abba, distinguish finishing this performance from the opportunity to bless another congregation. Compare the time test with one looking only at completion. Contrast the equal pairs with the one-versus-four case that Rabbi Eliezer and Rabbi Yehoshua debate. Here only an exact match is sought, prior to weighing additions and omissions. With a competent player compare the extra direction toward the listener requested in this case with the recognition and sound test alone. -/
namespace Talmud.HearingIntendingAndRepeating
open Catalog

def paragraph5 : List String := ["לא", "לשמוע", "לשמוע", "והא", "שמע", "סבור", "חמור", "בעלמא", "הוא"]
def paragraph6 : List String := ["איתיביה", "נתכוון", "שומע", "ולא", "נתכוון", "משמיע", "משמיע", "ולא", "נתכוון", "שומע", "לא", "יצא", "עד", "שיתכוון", "שומע", "ומשמיע", "בשלמא", "נתכוון", "משמיע", "ולא", "נתכוון", "שומע", "כסבור", "חמור", "בעלמא", "הוא", "אלא", "נתכוון", "שומע", "ולא", "נתכוון", "משמיע", "היכי", "משכחת", "לה", "לאו", "בתוקע", "לשיר"]
def paragraph7 : List String := ["דלמא", "דקא", "מנבח", "נבוחי"]
def paragraph12 : List String := ["והתניא", "סיים", "סיים", "ברכה", "אחת"]
def paragraph13 : List String := ["והתניא", "סיים", "כל", "ברכותיו", "שאני", "הכא", "כיון", "דאלו", "מתרמי", "ליה", "צבורא", "אחרינא", "הדר", "מברך", "כוליה", "יומא", "זמניה", "הוא"]
def paragraph14 : List String := ["ומנא", "תימרא", "דתנן", "הניתנין", "במתנה", "אחת", "שנתערבו", "בניתנין", "מתנה", "אחת", "ינתנו", "מתנה", "אחת", "מתן", "ד'", "במתן", "ד'", "ינתנו", "במתן", "ד'"]
def paragraph25 : List String := ["אמר", "ליה", "ר'", "זירא", "לשמעיה"]
def context28bp1 : List String := ["אבל", "הכא", "(ויקרא", "כג,", "כד)", "זכרון", "תרועה", "כתיב", "והאי", "מתעסק", "בעלמא", "הוא", "קמ\"ל", "אלמא", "קסבר", "רבא", "מצות", "אין", "צריכות", "כוונה"]
def context28bp10 : List String := ["מתיב", "רב", "שמן", "בר", "אבא", "מנין", "לכהן", "שעולה", "לדוכן", "שלא", "יאמר", "הואיל", "ונתנה", "לי", "תורה", "רשות", "לברך", "את", "ישראל", "אוסיף", "ברכה", "אחת", "משלי", "כגון", "(דברים", "א,", "יא)", "ה'", "אלהי", "אבותיכם", "יוסף", "עליכם", "ת\"ל", "(דברים", "ד,", "ב)", "לא", "תוסיפו", "על", "הדבר", "והא", "הכא", "כיון", "דבריך", "ליה", "עברה", "ליה", "זמניה", "וקתני", "דעבר"]
def context28bp15 : List String := ["מתן", "ד'", "במתן", "אחת", "ר\"א", "אומר", "ינתנו", "במתן", "ד'", "רבי", "יהושע", "אומר", "ינתנו", "במתן", "אחת"]
def context29ap1 : List String := ["איכוון", "ותקע", "לי", "אלמא", "קסבר", "משמיע", "בעי", "כוונה"]
def context28bp24 : List String := ["והא", "מתן", "דמים", "לרבי", "יהושע", "דלעבור", "ולא", "בעי", "כוונה", "אלא", "אמר", "רבא", "לצאת", "לא", "בעי", "כוונה", "לעבור", "בזמנו", "לא", "בעי", "כוונה", "שלא", "בזמנו", "בעי", "כוונה"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph25

open CompelledEatingAndMusic
def heardAct (recognized proper : Bool) := recognized && proper
def stillTime (finished repeatable : Bool) := !finished || repeatable
def commonCount (a b : Nat) := if a = b then some a else none

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context28bp1.drop 14).take 2 = ["קסבר", "רבא"]) else
  if p = «rav-shemen-bar-abba» then decide ((context28bp10.drop 1).take 4 = ["רב", "שמן", "בר", "אבא"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((context28bp15.drop 9).take 2 = ["רבי", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((context28bp15.drop 4).take 2 = ["ר\"א", "אומר"]) else
  if p = «rav-zera» then decide ((words.drop 97).take 2 = ["זירא", "לשמעיה"]) else
  false

theorem minimalAct (r p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 5).take 4 = ["סבור", "חמור", "בעלמא", "הוא"] ∧
     (words.drop 21).take 4 = ["עד", "שיתכוון", "שומע", "ומשמיע"] ∧
     (words.drop 47).take 4 = ["דלמא", "דקא", "מנבח", "נבוחי"]) ∧
    (fulfills true (heardAct r p) false false = false ↔ r = false ∨ p = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem anotherCongregation (f r : Bool) :
    (inPassage «rav-shemen-bar-abba» = true ∧
     (context28bp24.drop 16).take 5 = ["לעבור", "בזמנו", "לא", "בעי", "כוונה"] ∧
     (words.drop 53).take 3 = ["סיים", "ברכה", "אחת"] ∧
     (words.drop 62).take 12 = ["כיון", "דאלו", "מתרמי", "ליה", "צבורא", "אחרינא", "הדר", "מברך", "כוליה", "יומא", "זמניה", "הוא"]) ∧
    (stillTime f r ≠ (!f) ↔ f = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases r <;> decide

theorem equalMixtures :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 77).take 7 = ["הניתנין", "במתנה", "אחת", "שנתערבו", "בניתנין", "מתנה", "אחת"] ∧
     (words.drop 87).take 7 = ["מתן", "ד'", "במתן", "ד'", "ינתנו", "במתן", "ד'"]) ∧
    (commonCount 1 1 = some 1 ∧ commonCount 4 4 = some 4 ∧ commonCount 1 4 = none) := by
  refine ⟨by decide, ?_⟩
  decide

theorem addressedBlast (r p d : Bool) :
    (inPassage «rav-zera» = true ∧
     (context29ap1.drop 0).take 3 = ["איכוון", "ותקע", "לי"] ∧
     (words.drop 97).take 2 = ["זירא", "לשמעיה"]) ∧
    (fulfills true (heardAct r p) d true ≠ heardAct r p ↔ r = true ∧ p = true ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> cases d <;> decide

end Talmud.HearingIntendingAndRepeating
