import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 107b:1–2, 107b:6, 107b:9. Read twenty and thirty sela as eighty and one hundred twenty dinars. The same ten-dinar offsets fit both adjacent pairs, but the first two appraisals support a ceiling of one hundred. Use the value reading reported by Rabbi Ḥiyya bar Abba from Rabbi Yoḥanan. For an even valuation the two shares balance regardless of their areas. In the mishna’s order the outer ditch is six handbreadths, the inner three. Sum only the widths of the ditches, excluding gaps and the fence. -/
namespace Talmud.NinetyAndTwoDitches
open Catalog

def paragraph1 : List String := ["תשעין", "שוה", "והאי", "דקאמר", "עשרים", "דקא", "טעי", "עשרה", "לאחוריה", "והאי", "דקא", "אמר", "מנה", "קא", "טעי", "עשרה", "לקמיה"]
def paragraph2 : List String := ["אדרבה", "האי", "ארעא", "מאה", "ועשרה", "שויא", "והאי", "דקאמר", "מנה", "קא", "טעי", "עשרה", "לאחוריה", "והאי", "דקאמר", "שלשים", "קא", "טעי", "עשרה", "לקמיה", "נקוט", "מיהת", "תרי", "קמאי", "בידך", "דמתורת", "מנה", "לא", "מפקי", "ליה"]
def paragraph6 : List String := ["מתני׳", "האומר", "לחבירו", "חצי", "שדה", "אני", "מוכר", "לך", "משמנין", "ביניהן", "ונוטל", "חצי", "שדהו", "חציה", "בדרום", "אני", "מוכר", "לך", "משמנין", "ביניהן", "ונוטל", "חציה", "בדרום", "והוא", "מקבל", "עליו", "מקום", "הגדר", "חריץ", "ובן", "חריץ", "וכמה", "הוא", "חריץ", "ששה", "טפחים", "ובן", "חריץ", "שלשה:"]
def paragraph9 : List String := ["מקבל", "עליו", "מקום", "גדר", "כו':", "תאנא", "חריץ", "מבחוץ", "ובן", "חריץ", "מבפנים", "וזה", "וזה", "אחורי", "גדר"]

def words : List String := paragraph1 ++ paragraph2 ++ paragraph6 ++ paragraph9
def context107ap9 : List String := ["מאן", "דאמר", "נדון", "במנה", "מילתא", "מציעתא", "רבי", "אליעזר", "בר'", "צדוק", "אומר", "נדון", "בתשעים", "קא", "סבר", "הא", "ארעא"]
def context107bp7 : List String := ["גמ׳", "א\"ר", "חייא", "בר", "אבא", "א\"ר", "יוחנן", "לוקח", "נוטל", "כחוש", "שבו", "א\"ל", "רבי", "חייא", "בר", "אבא", "לרבי", "יוחנן", "והא", "אנן", "משמנין", "ביניהן", "תנן", "א\"ל", "אדאכלת", "כפנייתא", "בבבל", "תרגימנא", "מסיפא"]
def context107bp8 : List String := ["דקתני", "סיפא", "חציה", "בדרום", "אני", "מוכר", "לך", "משמנין", "ביניהן", "ונוטל", "חציה", "בדרום", "ואמאי", "משמנין", "ביניהן", "והא", "חציה", "בדרום", "אמר", "ליה", "אלא", "לדמי", "ה\"נ", "לדמי:"]
def centers (lo guess hi : Nat) := lo + 10 = guess ∧ guess + 10 = hi
def share (value : Nat) := value / 2
def outerWidth := 6
def innerWidth := 3
def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-tzadok-unspecified» then decide ((context107ap9.drop 6).take 7 = ["רבי", "אליעזר", "בר'", "צדוק", "אומר", "נדון", "בתשעים"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((context107bp7.drop 2).take 3 = ["חייא", "בר", "אבא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context107bp7.drop 5).take 2 = ["א\"ר", "יוחנן"]) else
  false

theorem lowerCenter  :
    (inPassage «rabbi-eliezer-b-tzadok-unspecified» = true ∧
     (words.drop 0).take 2 = ["תשעין", "שוה"] ∧
     (words.drop 20).take 3 = ["מאה", "ועשרה", "שויא"] ∧
     (words.drop 37).take 4 = ["נקוט", "מיהת", "תרי", "קמאי"]) ∧
    (centers 80 90 100 ∧ centers 100 110 120 ∧ 90 ≤ 100 ∧ ¬ 110 ≤ 100) := by
  refine ⟨by decide, ?_⟩
  unfold centers; decide

theorem valueNotArea (n : Nat) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 50).take 7 = ["חצי", "שדה", "אני", "מוכר", "לך", "משמנין", "ביניהן"]) ∧
    (((context107bp8.drop 20).take 4 = ["אלא", "לדמי", "ה\"נ", "לדמי:"]) ∧ (share (2*n) + share (2*n) = 2*n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold share; omega

theorem behindFence  :
    ((words.drop 92).take 5 = ["חריץ", "מבחוץ", "ובן", "חריץ", "מבפנים"]) ∧
    (outerWidth = 2 * innerWidth ∧ outerWidth + innerWidth = 9) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NinetyAndTwoDitches
