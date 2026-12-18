import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 16b:14–15. Count one for each transgression named. Expiring alone is also said of the generation of the flood, so both terms are required; they are used of Ishmael. -/
namespace Talmud.EsauFieldAndIshmaelRepentance
open Catalog

def paragraph14 : List String := ["בא", "על", "נערה", "מאורסה", "כתיב", "הכא", "(בראשית", "כה,", "כט)", "ויבא", "עשו", "מן", "השדה", "וכתיב", "התם", "(דברים", "כב,", "כז)", "כי", "בשדה", "מצאה", "הרג", "את", "הנפש", "כתיב", "הכא", "עיף", "וכתיב", "התם", "(ירמיהו", "ד,", "לא)", "אוי", "נא", "לי", "כי", "עיפה", "נפשי", "להורגים", "וכפר", "בעיקר", "כתיב", "הכא", "(בראשית", "כה,", "לב)", "למה", "זה", "לי", "וכתיב", "התם", "(שמות", "טו,", "ב)", "זה", "אלי", "ואנוהו", "וכפר", "בתחיית", "המתים", "דכתיב", "(בראשית", "כה,", "לב)", "הנה", "אנכי", "הולך", "למות", "ושט", "את", "הבכורה", "דכתיב", "(בראשית", "כה,", "לד)", "ויבז", "עשו", "את", "הבכורה"]
def paragraph15 : List String := ["ושעשה", "ישמעאל", "תשובה", "בימיו", "מנלן", "כי", "הא", "דרבינא", "ורב", "חמא", "בר", "בוזי", "הוו", "יתבי", "קמיה", "דרבא", "וקא", "מנמנם", "רבא", "א\"ל", "רבינא", "לרב", "חמא", "בר", "בוזי", "ודאי", "דאמריתו", "כל", "מיתה", "שיש", "בה", "גויעה", "זו", "היא", "מיתתן", "של", "צדיקים", "אמר", "ליה", "אין", "והא", "דור", "המבול", "אמר", "ליה", "אנן", "גויעה", "ואסיפה", "קאמרינן"]

def words : List String := paragraph14 ++ paragraph15
abbrev righteousDeath (expiring gathering : Bool) := expiring && gathering

def inPassage (p : Person) : Bool :=
  if p = «esau» then decide ((words.drop 10).take 1 = ["עשו"]) else
  if p = «ishmael» then decide ((words.drop 80).take 1 = ["ישמעאל"]) else
  if p = «rava» then decide ((words.drop 94).take 1 = ["דרבא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «jeremiah» then decide ((paragraph14.drop 29).take 1 = ["(ירמיהו"]) else
  if p = «ravina-unspecified» then decide ((paragraph15.drop 7).take 1 = ["דרבינא"]) else
  if p = «rav-hama-b-buzi» then decide ((paragraph15.drop 8).take 4 = ["ורב", "חמא", "בר", "בוזי"]) else
  false

theorem textualCase (a b c d e : Nat) :
    (participant «jeremiah» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rav-hama-b-buzi» = true) ∧
    ((inPassage «esau» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «rava» = true ∧
     (words.drop 0).take 4 = ["בא", "על", "נערה", "מאורסה"] ∧
     (words.drop 21).take 3 = ["הרג", "את", "הנפש"] ∧
     (words.drop 39).take 2 = ["וכפר", "בעיקר"] ∧
     (words.drop 57).take 3 = ["וכפר", "בתחיית", "המתים"] ∧
     (words.drop 68).take 3 = ["ושט", "את", "הבכורה"]) ∧
    (a = 1 → b = 1 → c = 1 → d = 1 → e = 1 → a + b + c + d + e = 5)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e g : Bool) :
    (participant «jeremiah» = true ∧
     participant «ravina-unspecified» = true ∧
     participant «rav-hama-b-buzi» = true) ∧
    ((inPassage «esau» = true ∧
     inPassage «ishmael» = true ∧
     inPassage «rava» = true ∧
     (words.drop 124).take 4 = ["אנן", "גויעה", "ואסיפה", "קאמרינן"]) ∧
    (righteousDeath e g = true ↔ e = true ∧ g = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases e <;> cases g <;> decide

end Talmud.EsauFieldAndIshmaelRepentance
