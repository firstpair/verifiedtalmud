import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 108a:10–12. Count the three places he names. They transgressed everything, yet the sentence was sealed only for robbery. -/
namespace Talmud.FloodGenerationSealed
open Catalog

def paragraph10 : List String := ["א\"ר", "יוחנן", "דור", "המבול", "ברבה", "קלקלו", "וברבה", "נידונו", "ברבה", "קלקלו", "שנאמר", "(בראשית", "ו,", "ה)", "וירא", "ה'", "כי", "רבה", "רעת", "האדם", "וברבה", "נידונו", "שנאמר", "(בראשית", "ז,", "יא)", "כל", "מעינות", "תהום", "רבה", "א\"ר", "יוחנן", "שלשה", "נשתיירו", "מהם", "בלועה", "דגדר", "וחמי", "טבריא", "ועיניא", "רבתי", "דבירם"]
def paragraph11 : List String := ["(בראשית", "ו,", "יב)", "כי", "השחית", "כל", "בשר", "את", "דרכו", "על", "הארץ", "א\"ר", "יוחנן", "מלמד", "שהרביעו", "בהמה", "על", "חיה", "וחיה", "על", "בהמה", "והכל", "על", "אדם", "ואדם", "על", "הכל", "א\"ר", "אבא", "בר", "כהנא", "וכולם", "חזרו", "חוץ", "מתושלמי"]
def paragraph12 : List String := ["(בראשית", "ו,", "ג)", "ויאמר", "ה'", "לנח", "קץ", "כל", "בשר", "בא", "לפני", "א\"ר", "יוחנן", "בא", "וראה", "כמה", "גדול", "כחה", "של", "חמס", "שהרי", "דור", "המבול", "עברו", "על", "הכל", "ולא", "נחתם", "עליהם", "גזר", "דינם", "עד", "שפשטו", "ידיהם", "בגזל", "שנאמר", "(בראשית", "ו,", "יג)", "כי", "מלאה", "הארץ", "חמס", "מפניהם", "והנני", "משחיתם", "את", "הארץ", "וכתיב", "(יחזקאל", "ז,", "יא)", "החמס", "קם", "למטה", "רשע", "לא", "מהם", "ולא", "מהמונם", "ולא", "מהמהם", "ולא", "נה", "בהם"]

def words : List String := paragraph10 ++ paragraph11 ++ paragraph12
abbrev sealed (_otherSins robbery : Bool) := robbery

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 1 = ["יוחנן"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rebbi-abba-b-kahana» then decide ((paragraph11.drop 28).take 3 = ["אבא", "בר", "כהנא"]) else
  if p = «ezekiel» then decide ((paragraph12.drop 49).take 1 = ["(יחזקאל"]) else
  if p = «noah» then decide ((paragraph12.drop 5).take 1 = ["לנח"]) else
  false

theorem textualCase (g t b : Nat) :
    (participant «rebbi-abba-b-kahana» = true ∧
     participant «ezekiel» = true ∧
     participant «noah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 32).take 3 = ["שלשה", "נשתיירו", "מהם"]) ∧
    (g = 1 → t = 1 → b = 1 → g + t + b = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (o r : Bool) :
    (participant «rebbi-abba-b-kahana» = true ∧
     participant «ezekiel» = true ∧
     participant «noah» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 103).take 9 = ["ולא", "נחתם", "עליהם", "גזר", "דינם", "עד", "שפשטו", "ידיהם", "בגזל"]) ∧
    (sealed o r = true ↔ r = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases o <;> cases r <;> decide

end Talmud.FloodGenerationSealed
