import VerifiedTalmud.Catalog
/-! 18b:9–10. His reply is that each river has its own course. The flag marks a place that follows the lenient report. The flag records that the knife touched the kernels of the cap. -/
namespace Talmud.SlantedCutLocalRule
open Catalog

def paragraph9 : List String := ["אמר", "ליה", "אביי", "לרב", "יוסף", "והא", "רבנן", "דאתו", "ממחוזא", "אמרי", "אמר", "רבי", "זירא", "משמיה", "דרב", "נחמן", "מוגרמת", "כשרה", "א\"ל", "נהרא", "נהרא", "ופשטיה"]
def paragraph10 : List String := ["רבי", "שמעון", "בן", "לקיש", "אכשר", "בחודא", "דכובעא", "קרי", "עליה", "רבי", "יוחנן", "גיסא", "גיסא", "אמר", "רב", "פפי", "משמיה", "דרבא", "פגע", "בחיטי", "טרפה"]

def words : List String := paragraph9 ++ paragraph10
abbrev accepted (lenientPlace : Bool) := lenientPlace
abbrev fit (touchedKernels : Bool) := !touchedKernels

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 4).take 1 = ["יוסף"]) else
  if p = «rav-zera» then decide ((words.drop 12).take 1 = ["זירא"]) else
  if p = «rav-nachman-b-yaakov» then decide ((words.drop 15).take 1 = ["נחמן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 23).take 3 = ["שמעון", "בן", "לקיש"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 32).take 1 = ["יוחנן"]) else
  if p = «rav-pappi» then decide ((words.drop 37).take 1 = ["פפי"]) else
  if p = «rava» then decide ((words.drop 39).take 1 = ["דרבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 16).take 2 = ["מוגרמת", "כשרה"] ∧
     (words.drop 19).take 3 = ["נהרא", "נהרא", "ופשטיה"]) ∧
    (accepted l = true ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (t : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rav-yosef-b-chiyya» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-nachman-b-yaakov» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-pappi» = true ∧
     inPassage «rava» = true ∧
     (words.drop 40).take 3 = ["פגע", "בחיטי", "טרפה"]) ∧
    (fit t = false ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SlantedCutLocalRule
