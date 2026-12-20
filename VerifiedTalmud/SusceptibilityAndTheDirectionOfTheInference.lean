import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 18b:5–7, 18b:8–10, 18b:17. In the account of Rabbi Akiva’s reading keep the source fixed. Food needs preparation for susceptibility, liquids need none. The difference therefore need not be a power of the source over vessels. Excluding like-to-like transmission from the stronger creeping-animal case suffices for the vessel case. Test the extra coverage supplied by that stronger exclusion when only the weaker one was given. Rav Ashi discusses Rabbi Yosei’s argument with Rav Kahana. Count one degree per contact. Of outcomes in degrees three through four, only the successor of degree three lies beyond the explicit example of meat touching a second. -/
namespace Talmud.SusceptibilityAndTheDirectionOfTheInference
open Catalog

def paragraph5 : List String := ["מאי", "איריא", "משקין", "משום", "דעלולין", "לקבל", "טומאה", "תיפוק", "ליה", "משום", "דליכא", "מידי", "אחרינא"]
def paragraph6 : List String := ["ה\"ק", "וכ\"ת", "אוכל", "חמור", "דמטמא", "משקין", "ניטמייה", "לכלי", "ההוא", "חומרא", "דמשקין", "הוא", "משום", "דמשקין", "עלולין", "לקבל", "טומאה"]
def paragraph7 : List String := ["ומה", "היא", "עלילתן", "שמקבלין", "טומאה", "שלא", "בהכשר"]
def paragraph8 : List String := ["יטמא", "דאין", "עושה", "כיוצא", "בה", "מהכא", "נפקא", "מהתם", "נפקא", "(ויקרא", "יא,", "לח)", "וכי", "יותן", "מים", "על", "זרע", "ונפל", "מנבלתם", "עליו", "טמא", "הוא", "הוא", "טמא", "ואין", "עושה", "טומאה", "כיוצא", "בה", "חד", "במשקין", "הבאין", "מחמת", "שרץ", "וחד", "במשקין", "הבאין", "מחמת", "כלי"]
def paragraph9 : List String := ["וצריכי", "דאי", "אשמועינן", "במשקין", "הבאין", "מחמת", "כלי", "משום", "דלא", "חמירי", "אבל", "במשקין", "הבאין", "מחמת", "שרץ", "דחמירי", "אימא", "עושה", "טומאה", "כיוצא", "בה"]
def paragraph10 : List String := ["ולשמעינן", "משקין", "הבאין", "מחמת", "שרץ", "וכ\"ש", "משקין", "הבאין", "מחמת", "כלי", "מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]
def paragraph17 : List String := ["שלישי", "מן", "התורה", "דכתיב", "(ויקרא", "ז,", "יט)", "והבשר", "אשר", "יגע"]
def context18bp11 : List String := ["א\"ל", "רבינא", "לרב", "אשי", "והא", "אמר", "רבא", "לא", "ר'", "יוסי", "סבר", "כר'", "עקיבא"]
def context18bp4 : List String := ["אמרת", "ק\"ו", "ומה", "משקה", "שמטמא", "אוכל", "אינו", "מטמא", "כלי", "אוכל", "שאין", "מטמא", "אוכל", "אינו", "דין", "שלא", "יטמא", "כלי", "הא", "מה", "אני", "מקיים", "יטמא", "לטמא", "את", "המשקין", "שהן", "עלולין", "לקבל", "טומאה"]
def context18bp14 : List String := ["אמר", "ליה", "רב", "אשי", "לרב", "כהנא", "בשלמא", "ר'", "יוסי", "לא", "סבר", "לה", "כר\"ע", "דתניא", "א\"ר", "יוסי", "מניין", "לרביעי", "בקודש", "שהוא", "פסול"]
def context18bp16 : List String := ["ולמדנו", "שלישי", "בקודש", "מן", "התורה", "ורביעי", "מקל", "וחומר"]
def context19ap1 : List String := ["בכל", "טמא", "לא", "יאכל", "מי", "לא", "עסקינן", "דנגע", "בשני", "רביעי", "מקל", "וחומר", "כדאמרינן"]
def words : List String := paragraph5 ++ paragraph6 ++ paragraph7 ++ paragraph8 ++ paragraph9 ++ paragraph10 ++ paragraph17

def receptive (liquid prepared : Bool) := liquid || prepared
def ruledOut (strong weaker : Bool) := strong || weaker

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((context18bp11.drop 12).take 1 = ["עקיבא"]) else
  if p = «rabbi-yose-b-chalafta» then decide ((context18bp14.drop 15).take 3 = ["יוסי", "מניין", "לרביעי"]) else
  if p = «rav-ashi» then decide ((context18bp14.drop 2).take 2 = ["רב", "אשי"]) else
  if p = «rav-kahana-unspecified-bavli» then decide ((context18bp14.drop 4).take 2 = ["לרב", "כהנא"]) else
  false

theorem receiver (p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     (context18bp4.drop 18).take 8 = ["הא", "מה", "אני", "מקיים", "יטמא", "לטמא", "את", "המשקין"] ∧
     (words.drop 0).take 7 = ["מאי", "איריא", "משקין", "משום", "דעלולין", "לקבל", "טומאה"] ∧
     (words.drop 21).take 4 = ["ההוא", "חומרא", "דמשקין", "הוא"] ∧
     (words.drop 33).take 4 = ["שמקבלין", "טומאה", "שלא", "בהכשר"]) ∧
    (receptive true p ≠ receptive false p ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem unequalImplications (s w : Bool) :
    ((words.drop 66).take 10 = ["חד", "במשקין", "הבאין", "מחמת", "שרץ", "וחד", "במשקין", "הבאין", "מחמת", "כלי"] ∧
     (words.drop 86).take 6 = ["אבל", "במשקין", "הבאין", "מחמת", "שרץ", "דחמירי"] ∧
     (words.drop 107).take 8 = ["מילתא", "דאתיא", "בקל", "וחומר", "טרח", "וכתב", "לה", "קרא"]) ∧
    ((ruledOut s w = true ∧ s = false) ↔ w = true ∧ s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem successor (n : Nat) :
    (inPassage «rabbi-yose-b-chalafta» = true ∧
     inPassage «rav-ashi» = true ∧
     inPassage «rav-kahana-unspecified-bavli» = true ∧
     (context18bp16.drop 5).take 3 = ["ורביעי", "מקל", "וחומר"] ∧
     (context19ap1.drop 4).take 5 = ["מי", "לא", "עסקינן", "דנגע", "בשני"] ∧
     (words.drop 115).take 3 = ["שלישי", "מן", "התורה"]) ∧
    ((3 ≤ n+1 ∧ n+1 ≤ 4 ∧ n ≠ 2) ↔ n = 3) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.SusceptibilityAndTheDirectionOfTheInference
