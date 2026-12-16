import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 40b:21–22. The unqualified term means sun-scorched dates under either reading of the longer expression. The report leaves the allocation between Il’a and Zeira anonymous. Only the qualified term distinguishes the two positions. -/
namespace Talmud.UnqualifiedNovelotAndTheDateDispute
open Catalog

def paragraph21 : List String := ["אלא", "בנובלות", "סתמא", "כ\"ע", "לא", "פליגי", "דבושלי", "כמרא", "נינהו", "כי", "פליגי", "בנובלות", "תמרה", "דתנן", "הקלין", "שבדמאי", "השיתין", "והרימין", "והעוזרדין", "בנות", "שוח", "ובנות", "שקמה", "וגופנין", "ונצפה", "ונובלות", "תמרה"]
def paragraph22 : List String := ["שיתין", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "מין", "תאנים", "רימין", "כנדי", "העוזרדין", "טולשי", "בנות", "שוח", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "תאיני", "חיורתא", "בנות", "שקמה", "אמר", "רבה", "בר", "בר", "חנה", "א\"ר", "יוחנן", "דובלי", "גופנין", "שילהי", "גופני", "נצפה", "פרחה", "נובלות", "תמרה", "ר'", "אילעא", "ור'", "זירא", "חד", "אמר", "בושלי", "כמרא", "וחד", "אמר", "תמרי", "דזיקא"]

def words : List String := paragraph21 ++ paragraph22
abbrev sun136 (qualified windReading : Bool) := !(qualified && windReading)

def inPassage (p : Person) : Bool :=
  if p = «rabbah-bar-bar-chanah» then decide ((words.drop 29).take 4 = ["רבה", "בר", "בר", "חנה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 33).take 2 = ["א\"ר", "יוחנן"]) else
  if p = «rabbi-ilaa» then decide ((words.drop 69).take 2 = ["ר'", "אילעא"]) else
  if p = «rav-zera» then decide ((words.drop 71).take 2 = ["ור'", "זירא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 1).take 8 = ["בנובלות", "סתמא", "כ\"ע", "לא", "פליגי", "דבושלי", "כמרא", "נינהו"] ∧
     (words.drop 9).take 4 = ["כי", "פליגי", "בנובלות", "תמרה"]) ∧
    (sun136 false w = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (q : Bool) :
    (inPassage «rabbah-bar-bar-chanah» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ilaa» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 67).take 14 = ["נובלות", "תמרה", "ר'", "אילעא", "ור'", "זירא", "חד", "אמר", "בושלי", "כמרא", "וחד", "אמר", "תמרי", "דזיקא"]) ∧
    (sun136 q false ≠ sun136 q true ↔ q = true) := by
  refine ⟨by decide, ?_⟩
  cases q <;> decide

end Talmud.UnqualifiedNovelotAndTheDateDispute
