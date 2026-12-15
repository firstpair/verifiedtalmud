import VerifiedTalmud.Catalog
/-! 5a:9–13. Enumerate only the one-day and seven-day examples. No exclusion of unlisted cases is inferred. Use the analogy for the ideal duration. Keep the separate indispensability argument about Aaron’s inauguration outside the later validity test. -/
namespace Talmud.SevenDaysAndLaterAppointments
open Catalog

def paragraph9 : List String := ["ולדורות", "מנא", "לן", "דלא", "מעכבא", "דתניא", "(ויקרא", "טז,", "לב)", "וכפר", "הכהן", "אשר", "ימשח", "אותו", "ואשר", "ימלא", "את", "ידו", "לכהן", "תחת", "אביו", "מה", "תלמוד", "לומר"]
def paragraph10 : List String := ["לפי", "שנאמר", "(שמות", "כט,", "ל)", "שבעת", "ימים", "ילבשם", "הכהן", "תחתיו", "מבניו", "אין", "לי", "אלא", "נתרבה", "שבעה", "ונמשח", "שבעה", "נתרבה", "שבעה", "ונמשח", "יום", "אחד", "נתרבה", "יום", "אחד", "ונמשח", "שבעה", "מניין", "תלמוד", "לומר", "אשר", "ימשח", "אותו", "ואשר", "ימלא", "את", "ידו", "מ\"מ"]
def paragraph11 : List String := ["אשכחן", "ריבוי", "שבעה", "לכתחלה", "משיחה", "שבעה", "לכתחלה", "מנא", "לן"]
def paragraph12 : List String := ["איבעית", "אימא", "מדאיצטריך", "קרא", "למעוטה", "ואיבעית", "אימא", "דאמר", "קרא", "(שמות", "כט,", "כט)", "ובגדי", "הקדש", "אשר", "לאהרן", "יהיו", "לבניו", "אחריו", "למשחה", "בהם", "ולמלא", "בם", "את", "ידם", "איתקש", "משיחה", "לריבוי", "מה", "ריבוי", "שבעה", "אף", "משיחה", "שבעה"]
def paragraph13 : List String := ["מאי", "טעמא", "דמ\"ד", "כל", "הכתוב", "בהן", "מעכב", "אמר", "רבי", "יצחק", "בר", "ביסנא", "אמר", "קרא", "(שמות", "כט,", "לה)", "ועשית", "לאהרן", "ולבניו", "ככה", "ככה", "עיכובא", "הוא", "תינח", "כל"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11 ++ paragraph12 ++ paragraph13
abbrev specified (dress oil : Nat) := (dress = 7 ∧ (oil = 1 ∨ oil = 7)) ∨ (dress = 1 ∧ oil = 7)
abbrev ideal (dress oil : Nat) := dress = 7 ∧ oil = 7

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 87).take 1 = ["לאהרן"]) else
  if p = «rav-yitzhak-b-bisna» then decide ((words.drop 114).take 4 = ["רבי", "יצחק", "בר", "ביסנא"]) else
  false

theorem textualCase  :
    (inPassage «aaron» = true ∧
     inPassage «rav-yitzhak-b-bisna» = true ∧
     (words.drop 0).take 5 = ["ולדורות", "מנא", "לן", "דלא", "מעכבא"] ∧
     (words.drop 42).take 10 = ["נתרבה", "שבעה", "ונמשח", "יום", "אחד", "נתרבה", "יום", "אחד", "ונמשח", "שבעה"]) ∧
    (specified 7 1 ∧ specified 1 7 ∧ specified 7 7) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (d o : Nat) :
    (inPassage «aaron» = true ∧
     inPassage «rav-yitzhak-b-bisna» = true ∧
     (words.drop 67).take 5 = ["משיחה", "שבעה", "לכתחלה", "מנא", "לן"] ∧
     (words.drop 100).take 6 = ["מה", "ריבוי", "שבעה", "אף", "משיחה", "שבעה"] ∧
     (words.drop 113).take 5 = ["אמר", "רבי", "יצחק", "בר", "ביסנא"] ∧
     (words.drop 123).take 7 = ["ועשית", "לאהרן", "ולבניו", "ככה", "ככה", "עיכובא", "הוא"]) ∧
    (specified d o → (ideal d o ↔ d + o = 14)) := by
  refine ⟨by decide, ?_⟩
  unfold specified ideal; omega

end Talmud.SevenDaysAndLaterAppointments
