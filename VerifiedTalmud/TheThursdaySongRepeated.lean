import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 30b:14, 30b:15. For Rav Aḥa bar Huna’s example, assume timely witnesses allow the alternative opening. Delayed identification and coincidence of the weekday song are jointly necessary for repetition in this case. For the dispute illustrated by Rabbi Zeira’s instruction to Ahava, allow the same song when it already fits the day. Then the two policies differ only where that independent reason is missing. -/
namespace Talmud.TheThursdaySongRepeated
open Catalog

def paragraph14 : List String := ["אלא", "מהו", "אומר", "(תהלים", "פא,", "ז)", "הסירותי", "מסבל", "שכמו", "ואם", "באו", "עדים", "אחר", "תמיד", "של", "שחר", "אומר", "הרנינו", "אע\"פ", "שחוזר", "וכופל", "את", "הפרק"]
def paragraph15 : List String := ["אי", "אמרת", "בשלמא", "כל", "היכא", "דמסתפקא", "אמרינן", "שירה", "דחול", "היינו", "דקאמר", "אומרו", "וכופלו", "אלא", "אי", "אמרת", "לא", "אמור", "כלל", "מאי", "אומרו", "וכופלו"]
def context30bp12 : List String := ["מתיב", "רב", "אחא", "בר", "הונא", "תמיד", "של", "ראש", "השנה", "שחרית", "קרב", "כהלכתו", "במוסף", "מהו", "אומר", "(תהלים", "פא,", "ב)", "הרנינו", "לאלהים", "עוזנו", "הריעו", "לאלהי", "יעקב", "במנחה", "מהו", "אומר", "(תהלים", "כט,", "ח)", "קול", "ה'", "יחיל", "מדבר"]
def context30bp13 : List String := ["ובזמן", "שחל", "ראש", "השנה", "להיות", "בחמישי", "בשבת", "שהשירה", "שלו", "הרנינו", "לאלהים", "עוזנו", "לא", "היה", "אומר", "בשחרית", "הרנינו", "מפני", "שחוזר", "וכופל", "את", "הפרק"]
def context30bp10 : List String := ["אמר", "לו", "רבי", "זירא", "לאהבה", "בריה", "פוק", "תני", "להו", "התקינו", "שלא", "יהו", "מקבלין", "עדות", "החדש", "אלא", "כדי", "שיהא", "שהות", "ביום", "להקריב", "תמידין", "ומוספין", "ונסכיהם", "ולומר", "שירה", "שלא", "בשיבוש", "אי", "אמרת", "בשלמא", "אמור", "שירה", "דחול", "היינו", "דאיכא", "שיבוש", "אלא", "אי", "אמרת", "לא", "אמור", "כלל", "מאי", "שיבוש", "איכא"]
def context30bp9 : List String := ["גמ׳", "מה", "קלקול", "קלקלו", "הלוים", "בשיר", "הכא", "תרגימו", "שלא", "אמרו", "שירה", "כל", "עיקר", "רבי", "זירא", "אמר", "שאמרו", "שירה", "של", "חול", "עם", "תמיד", "של", "בין", "הערבים"]
def context31ap1 : List String := ["שאני", "התם", "דשירה", "דיומיה", "היא"]
def words : List String := paragraph14 ++ paragraph15

def repeats (thursday witnessesLate ordinaryWhenUnsure : Bool) :=
  thursday && witnessesLate && ordinaryWhenUnsure
def morning (ordinaryWhenUnsure alreadyFits : Bool) :=
  ordinaryWhenUnsure || alreadyFits

def inPassage (p : Person) : Bool :=
  if p = «rav-aha-b-rav-huna» then decide ((context30bp12.drop 1).take 4 = ["רב", "אחא", "בר", "הונא"]) else
  if p = «rav-zera» then decide ((context30bp10.drop 2).take 2 = ["רבי", "זירא"]) else
  if p = «ahava-b-rabbi-zeira» then decide ((context30bp10.drop 4).take 2 = ["לאהבה", "בריה"]) else
  false

theorem lateWitnesses (t l : Bool) :
    (inPassage «rav-aha-b-rav-huna» = true ∧
     (context30bp13.drop 1).take 6 = ["שחל", "ראש", "השנה", "להיות", "בחמישי", "בשבת"] ∧
     (words.drop 9).take 14 = ["ואם", "באו", "עדים", "אחר", "תמיד", "של", "שחר", "אומר", "הרנינו", "אע\"פ", "שחוזר", "וכופל", "את", "הפרק"]) ∧
    (repeats t l true ≠ repeats t l false ↔ t = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases l <;> decide

theorem exceptionalDay (f : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «ahava-b-rabbi-zeira» = true ∧
     (context30bp9.drop 16).take 4 = ["שאמרו", "שירה", "של", "חול"] ∧
     (context31ap1.drop 0).take 5 = ["שאני", "התם", "דשירה", "דיומיה", "היא"] ∧
     (words.drop 23).take 9 = ["אי", "אמרת", "בשלמא", "כל", "היכא", "דמסתפקא", "אמרינן", "שירה", "דחול"] ∧
     (words.drop 42).take 3 = ["מאי", "אומרו", "וכופלו"]) ∧
    (morning true f ≠ morning false f ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.TheThursdaySongRepeated
