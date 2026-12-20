import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 19b:15–17. The challenge to Rav’s principle as transmitted by Rav Yehuda concerns interruption for burial. In the absence of an unattended corpse neither errand is abandoned on the relative’s account. The next page completes the contrast. At least one pending errand is assumed. Compare Rav bar Shaba and Rav Kahana’s rabbinic concession with the specific passive omission here. Neither ground reaches an active violation of Torah law in Rav’s case. -/
namespace Talmud.TheSisterAndTheUnattendedDead
open Catalog

def paragraph15 : List String := ["ת\"ש"]
def paragraph16 : List String := ["(במדבר", "ו,", "ז)", "ולאחותו", "מה", "תלמוד", "לומר", "הרי", "שהיה", "הולך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו", "ושמע", "שמת", "לו", "מת", "יכול", "יחזור", "ויטמא", "אמרת", "לא", "יטמא"]
def paragraph17 : List String := ["יכול", "כשם", "שאינו", "מטמא", "להם", "כך", "אינו", "מטמא", "למת", "מצוה", "ת\"ל", "ולאחותו", "לאחותו", "הוא", "דאינו", "מטמא"]
def context19bp2 : List String := ["אמר", "רב", "יהודה", "אמר", "רב", "המוצא", "כלאים", "בבגדו", "פושטן", "אפי'", "בשוק", "מ\"ט", "(משלי", "כא,", "ל)", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'", "כ\"מ", "שיש", "חלול", "השם", "אין", "חולקין", "כבוד", "לרב"]
def context19bp10 : List String := ["ואמאי", "לימא", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'", "תרגמה", "רב", "בר", "שבא", "קמיה", "דרב", "כהנא", "בלאו", "(דברים", "יז,", "יא)", "דלא", "תסור", "אחיכו", "עליה", "לאו", "דלא", "תסור", "דאורייתא", "היא"]
def context19bp11 : List String := ["אמר", "רב", "כהנא", "גברא", "רבה", "אמר", "מילתא", "לא", "תחיכו", "עליה", "כל", "מילי", "דרבנן", "אסמכינהו", "על", "לאו", "דלא", "תסור", "ומשום", "כבודו", "שרו", "רבנן"]
def context20ap1 : List String := ["אבל", "מטמא", "הוא", "למת", "מצוה", "אמאי", "לימא", "אין", "חכמה", "ואין", "תבונה", "ואין", "עצה", "לנגד", "ה'"]
def context20ap2 : List String := ["שאני", "התם", "דכתיב", "ולאחותו"]
def context20ap3 : List String := ["וליגמר", "מינה", "שב", "ואל", "תעשה", "שאני:"]
def words : List String := paragraph15 ++ paragraph16 ++ paragraph17

def leaveTask (paschal circumcision unattended : Bool) := (paschal || circumcision) && unattended
def defer (rabbinic passive : Bool) := rabbinic || passive

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((context19bp2.drop 3).take 2 = ["אמר", "רב"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((context19bp2.drop 0).take 3 = ["אמר", "רב", "יהודה"]) else
  if p = «rav-bar-sheva» then decide ((context19bp10.drop 11).take 3 = ["רב", "בר", "שבא"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context19bp11.drop 0).take 3 = ["אמר", "רב", "כהנא"]) else
  false

theorem departure (p c alone : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 0).take 1 = ["ת\"ש"] ∧
     (words.drop 8).take 9 = ["הרי", "שהיה", "הולך", "לשחוט", "את", "פסחו", "ולמול", "את", "בנו"]) ∧
    (leaveTask p c false = false ∧ leaveTask p c alone = leaveTask c p alone) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> cases alone <;> decide

theorem specialCase (p c alone : Bool) :
    (inPassage «rav-bar-sheva» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (context20ap1.drop 0).take 5 = ["אבל", "מטמא", "הוא", "למת", "מצוה"] ∧
     (context20ap2.drop 0).take 4 = ["שאני", "התם", "דכתיב", "ולאחותו"] ∧
     (context20ap3.drop 2).take 4 = ["שב", "ואל", "תעשה", "שאני:"] ∧
     (words.drop 27).take 10 = ["יכול", "כשם", "שאינו", "מטמא", "להם", "כך", "אינו", "מטמא", "למת", "מצוה"] ∧
     (words.drop 39).take 4 = ["לאחותו", "הוא", "דאינו", "מטמא"]) ∧
    ((p || c) = true → (leaveTask p c alone = alone ∧ defer false true = true ∧ defer false false = false ∧ defer true false = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases c <;> cases alone <;> decide

end Talmud.TheSisterAndTheUnattendedDead
