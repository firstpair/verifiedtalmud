import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 76a:18–19, 76a:22. Rabbi Meir’s exceptions include the nazirite’s peace offering by the cited comparison. Count ten per kind as the ideal. Shmuel’s report through Rav Tovi bar Kisna treats four loaves for the thanks offering as sufficient under the later conditions. The continuation gives a version listing the thanks and nazirite loaves as additional exceptions only for some teachers. Compare strict and flexible counts while requiring the priestly portion to have been set aside at kneading. -/
namespace Talmud.TenLoavesOfEachKind
open Catalog

def paragraph18 : List String := ["חוץ", "מלחמי", "תודה", "ונזירות", "שהן", "באות", "עשר", "עשר:", "לחמי", "תודה", "בהדיא", "כתיב", "בהו"]
def paragraph19 : List String := ["נזירות", "דאמר", "מר", "שלמיו", "לרבות", "שלמי", "נזיר"]
def paragraph22 : List String := ["מיתיבי", "כל", "המנחות", "שריבה", "במדת", "חלתן", "או", "שמיעט", "במדת", "חלתן", "כשרות", "חוץ", "מלחם", "הפנים", "וחביתי", "כוהן", "גדול", "ולחמי", "תודה", "ונזירות", "הוא"]
def context76ap1 : List String := ["מתני׳", "כל", "המנחות", "טעונות", "שלש", "מאות", "שיפה", "וחמש", "מאות", "בעיטה", "שיפה", "ובעיטה", "בחיטין", "ור'", "יוסי", "אומר", "בבצק", "כל", "המנחות", "באות", "עשר", "עשר", "חוץ", "מלחם", "הפנים", "וחביתי", "כהן", "גדול", "שהם", "באות", "שתים", "עשרה", "דברי", "רבי", "יהודה", "רבי", "מאיר", "אומר", "כולם", "באות", "שתים", "עשרה", "חוץ", "מחלות", "תודה", "ונזירות", "שהן", "באות", "עשר", "עשר:"]
def context76ap20 : List String := ["אמר", "רב", "טובי", "בר", "קיסנא", "אמר", "שמואל", "לחמי", "תודה", "שאפאן", "ארבע", "חלות", "יצא", "והא", "בעינן", "ארבעים", "למצוה"]
def context76ap21 : List String := ["והא", "בעי", "אפרושי", "תרומה", "מינייהו", "וכי", "תימא", "דמפריש", "מכל", "חדא", "וחדא", "אחד", "אמר", "רחמנא", "שלא", "יטול", "פרוס", "דאפרשינהו", "בלישה"]
def context76bp1 : List String := ["דאמר", "כי", "האי", "תנא", "דתניא", "כל", "המנחות", "שריבה", "במדת", "חלתן", "או", "שמיעט", "במדת", "חלתן", "כשרות", "חוץ", "מלחם", "הפנים", "וחביתי", "כהן", "גדול", "ויש", "אומרים", "אף", "לחמי", "תודה", "ונזירות"]
def words : List String := paragraph18 ++ paragraph19 ++ paragraph22

def ideal (kinds : Nat) := 10 * kinds
def sufficient (fixed countRight reserved : Bool) := reserved && (!fixed || countRight)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((context76ap1.drop 35).take 3 = ["רבי", "מאיר", "אומר"]) else
  if p = «rav-tovi-b-kisna» then decide ((context76ap20.drop 0).take 5 = ["אמר", "רב", "טובי", "בר", "קיסנא"]) else
  if p = «shmuel-(amora)» then decide ((context76ap20.drop 5).take 2 = ["אמר", "שמואל"]) else
  false

theorem perKind (k : Nat) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rav-tovi-b-kisna» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (context76ap20.drop 7).take 6 = ["לחמי", "תודה", "שאפאן", "ארבע", "חלות", "יצא"] ∧
     (context76ap20.drop 15).take 2 = ["ארבעים", "למצוה"] ∧
     (words.drop 0).take 8 = ["חוץ", "מלחמי", "תודה", "ונזירות", "שהן", "באות", "עשר", "עשר:"] ∧
     (words.drop 16).take 4 = ["שלמיו", "לרבות", "שלמי", "נזיר"]) ∧
    (ideal k = 40 ↔ k = 4) := by
  refine ⟨by decide, ?_⟩
  unfold ideal
  omega

theorem mandatoryOrIdeal (c r : Bool) :
    (inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-tovi-b-kisna» = true ∧
     (context76ap20.drop 7).take 6 = ["לחמי", "תודה", "שאפאן", "ארבע", "חלות", "יצא"] ∧
     (context76ap21.drop 17).take 2 = ["דאפרשינהו", "בלישה"] ∧
     (context76bp1.drop 21).take 6 = ["ויש", "אומרים", "אף", "לחמי", "תודה", "ונזירות"] ∧
     (words.drop 21).take 10 = ["כל", "המנחות", "שריבה", "במדת", "חלתן", "או", "שמיעט", "במדת", "חלתן", "כשרות"] ∧
     (words.drop 37).take 4 = ["ולחמי", "תודה", "ונזירות", "הוא"]) ∧
    (sufficient false c r ≠ sufficient true c r ↔ c = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases r <;> decide

end Talmud.TenLoavesOfEachKind
