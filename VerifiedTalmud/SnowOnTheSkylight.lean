import VerifiedTalmud.Catalog
/-! 35b:8–9. Reckon six handbreadths to the cubit. Shemaya and Avtalyon found the student under it; he is named Hillel in the preceding paragraph. Count the towns on land and the matching ships at sea. -/
namespace Talmud.SnowOnTheSkylight
open Catalog

def paragraph8 : List String := ["אמרו", "אותו", "היום", "ערב", "שבת", "היה", "ותקופת", "טבת", "היתה", "וירד", "עליו", "שלג", "מן", "השמים", "כשעלה", "עמוד", "השחר", "אמר", "לו", "שמעיה", "לאבטליון", "אבטליון", "אחי", "בכל", "יום", "הבית", "מאיר", "והיום", "אפל", "שמא", "יום", "המעונן", "הוא", "הציצו", "עיניהן", "וראו", "דמות", "אדם", "בארובה", "עלו", "ומצאו", "עליו", "רום", "שלש", "אמות", "שלג", "פרקוהו", "והרחיצוהו", "וסיכוהו", "והושיבוהו", "כנגד", "המדורה", "אמרו", "ראוי", "זה", "לחלל", "עליו", "את", "השבת"]
def paragraph9 : List String := ["עשיר", "אומרים", "לו", "מפני", "מה", "לא", "עסקת", "בתורה", "אם", "אומר", "עשיר", "הייתי", "וטרוד", "הייתי", "בנכסי", "אומרים", "לו", "כלום", "עשיר", "היית", "יותר", "מרבי", "אלעזר", "אמרו", "עליו", "על", "רבי", "אלעזר", "בן", "חרסום", "שהניח", "לו", "אביו", "אלף", "עיירות", "ביבשה", "וכנגדן", "אלף", "ספינות", "בים", "ובכל", "יום", "ויום", "נוטל", "נאד", "של", "קמח", "על", "כתיפו", "ומהלך", "מעיר", "לעיר", "וממדינה", "למדינה", "ללמוד", "תורה"]

def words : List String := paragraph8 ++ paragraph9
abbrev handbreadths (cubits : Nat) : Nat := 6 * cubits
abbrev holdings (towns ships : Nat) : Nat := towns + ships

def inPassage (p : Person) : Bool :=
  if p = «shemaya-the-teacher» then decide ((words.drop 19).take 1 = ["שמעיה"]) else
  if p = «avtalyon» then decide ((words.drop 20).take 1 = ["לאבטליון"]) else
  if p = «rabbi-elazar-b-charsum» then decide ((words.drop 85).take 4 = ["רבי", "אלעזר", "בן", "חרסום"]) else
  false

theorem textualCase  :
    (inPassage «shemaya-the-teacher» = true ∧
     inPassage «avtalyon» = true ∧
     inPassage «rabbi-elazar-b-charsum» = true ∧
     (words.drop 42).take 4 = ["רום", "שלש", "אמות", "שלג"]) ∧
    (handbreadths 3 = 18) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shemaya-the-teacher» = true ∧
     inPassage «avtalyon» = true ∧
     inPassage «rabbi-elazar-b-charsum» = true ∧
     (words.drop 92).take 7 = ["אלף", "עיירות", "ביבשה", "וכנגדן", "אלף", "ספינות", "בים"]) ∧
    (holdings 1000 1000 = 2000) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SnowOnTheSkylight
