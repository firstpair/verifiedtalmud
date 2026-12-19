import VerifiedTalmud.Catalog
/-! 98b:1, 98b:5, 98b:10–11, 98b:12–13, 98b:14–16. Of the three deaths claimed as loans one is denied, one admitted and the last uncertain. Given the resulting duty to swear, inability to do so requires payment. Measure the disputed property in half units. Equal division gives the entire value once the two shares are recombined. In Rabbi Abba bar Memel’s sequence the owner initially worked for the borrower. Parameterize whether the intervening hire breaks continuity. An intervening loan raises the same question for two rentals. Exhibit the two outcomes and retain the text’s suspension of judgment. For the listed messengers the borrower can request or assent to delivery. Read return in the corresponding direction. The next discussion questions the particular case of a slave. -/
namespace Talmud.AChangeBetweenHiringAndBorrowing
open Catalog

def paragraph1 : List String := ["שואל", "חדא", "להד\"מ", "וחדא", "אין", "דשאלה", "מתה", "ואידך", "לא", "ידענא", "אי", "דשכירות", "מתה", "ודקיימא", "דשאלה", "או", "דשאלה", "מתה", "ודקיימא", "דשכירות", "דמתוך", "שאינו", "יכול", "לישבע", "משלם:"]
def paragraph5 : List String := ["זה", "אומר", "איני", "יודע", "וזה", "אומר", "כו':", "הא", "מני", "סומכוס", "היא", "דאמר", "ממון", "המוטל", "בספק", "חולקין"]
def paragraph10 : List String := ["את\"ל", "לא", "אמרינן", "כיון", "דשייכא", "במקצת", "כמאן", "דשייכא", "בכולה", "דמי", "שאלה", "בבעלים", "ושכרה", "שלא", "בבעלים", "וחזר", "ושאלה", "מהו"]
def paragraph11 : List String := ["הדר", "אתיא", "לה", "שאלה", "לדוכתה", "או", "דלמא", "אפסיקא", "לה", "שכירות", "ביני", "וביני"]
def paragraph12 : List String := ["שכרה", "בבעלים", "ושאלה", "וחזר", "ושכרה", "מהו", "מי", "אמרינן", "אתיא", "לה", "שכירות", "לדוכתה", "או", "דלמא", "אפסיקא", "לה", "שאלה", "ביני", "וביני"]
def paragraph13 : List String := ["תיקו:"]
def paragraph14 : List String := ["מתני׳", "השואל", "את", "הפרה", "ושלחה", "לו", "ביד", "בנו", "ביד", "עבדו", "ביד", "שלוחו", "או", "ביד", "בנו", "ביד", "עבדו", "ביד", "שלוחו", "של", "שואל", "ומתה", "פטור"]
def paragraph15 : List String := ["אמר", "לו", "השואל", "שלחה", "לי", "ביד", "בני", "ביד", "עבדי", "ביד", "שלוחי", "או", "ביד", "בנך", "ביד", "עבדך", "ביד", "שלוחך", "או", "שאמר", "לו", "המשאיל", "הריני", "משלחה", "לך", "ביד", "בני", "ביד", "עבדי", "ביד", "שלוחי", "או", "ביד", "בנך", "ביד", "עבדך", "ביד", "שלוחך", "וא\"ל", "השואל", "שלח", "ושלחה", "ומתה", "חייב"]
def paragraph16 : List String := ["וכן", "בשעה", "שמחזירה", "גמ׳"]

def words : List String := paragraph1 ++ paragraph5 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13 ++ paragraph14 ++ paragraph15 ++ paragraph16
def context98bp5 : List String := ["זה", "אומר", "איני", "יודע", "וזה", "אומר", "כו':", "הא", "מני", "סומכוס", "היא", "דאמר", "ממון", "המוטל", "בספק", "חולקין"]
def context98bp6 : List String := ["בעי", "ר'", "אבא", "בר", "ממל", "שאלה", "בבעלים", "שכרה", "שלא", "בבעלים", "מהו"]
def context98ap9 : List String := ["סיפא", "בד'", "דא\"ל", "ד'", "פרות", "נתתי", "לך", "ג'", "בשאלה", "חדא", "בשכירות", "ומתו", "הנך", "ג'", "דשאלה", "וא\"ל"]
def context99ap1 : List String := ["ביד", "עבדו", "חייב", "יד", "עבד", "כיד", "רבו"]
def pay (oathDue canSwear : Bool) := oathDue && !canSwear
def restore (interruptionBreaks initial : Bool) := initial && !interruptionBreaks
def inTransit (asked accepted : Bool) := asked || accepted
def inPassage (p : Person) : Bool :=
  if p = «sumkhos» then decide ((context98bp5.drop 9).take 2 = ["סומכוס", "היא"]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((context98bp6.drop 0).take 5 = ["בעי", "ר'", "אבא", "בר", "ממל"]) else
  false

theorem partialAdmission (can : Bool) :
    ((words.drop 1).take 4 = ["חדא", "להד\"מ", "וחדא", "אין"] ∧
     (words.drop 20).take 5 = ["דמתוך", "שאינו", "יכול", "לישבע", "משלם:"]) ∧
    (((context98ap9.drop 7).take 4 = ["ג'", "בשאלה", "חדא", "בשכירות"]) ∧ (pay true can = !can ∧ 1+1+1 = 3 ∧ 3+1 = 4)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases can <;> decide

theorem divide (n : Nat) :
    (inPassage «sumkhos» = true ∧
     (words.drop 32).take 9 = ["הא", "מני", "סומכוס", "היא", "דאמר", "ממון", "המוטל", "בספק", "חולקין"]) ∧
    (n + n = 2 * n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem loanAgain (breaks : Bool) :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 51).take 7 = ["שאלה", "בבעלים", "ושכרה", "שלא", "בבעלים", "וחזר", "ושאלה"] ∧
     (words.drop 66).take 5 = ["אפסיקא", "לה", "שכירות", "ביני", "וביני"]) ∧
    (restore breaks true = !breaks) := by
  refine ⟨by decide, ?_⟩
  cases breaks <;> decide

theorem rentAgain  :
    (inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     (words.drop 71).take 5 = ["שכרה", "בבעלים", "ושאלה", "וחזר", "ושכרה"] ∧
     (words.drop 90).take 1 = ["תיקו:"]) ∧
    (restore true true ≠ restore false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem sending (assent request : Bool) :
    ((words.drop 95).take 4 = ["ושלחה", "לו", "ביד", "בנו"] ∧
     (words.drop 114).take 5 = ["אמר", "לו", "השואל", "שלחה", "לי"] ∧
     (words.drop 152).take 3 = ["וא\"ל", "השואל", "שלח"] ∧
     (words.drop 158).take 3 = ["וכן", "בשעה", "שמחזירה"]) ∧
    (((context99ap1.drop 3).take 4 = ["יד", "עבד", "כיד", "רבו"]) ∧ (inTransit false false = false ∧ inTransit true assent = true ∧ inTransit request true = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases assent <;> cases request <;> decide

end Talmud.AChangeBetweenHiringAndBorrowing
