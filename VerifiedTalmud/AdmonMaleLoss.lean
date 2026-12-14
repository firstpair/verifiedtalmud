import VerifiedTalmud.Catalog
/-! 108b:2–4. The flag marks a large estate. Rava rejects Abaye’s reading that turns on Torah study. On his own reading the son, fit to inherit a large estate, loses with a small one. -/
namespace Talmud.AdmonMaleLoss
open Catalog

def paragraph2 : List String := ["מתני׳", "אדמון", "אומר", "שבעה", "מי", "שמת", "והניח", "בנים", "ובנות", "בזמן", "שהנכסים", "מרובין", "הבנים", "יורשים", "והבנות", "נזונות", "ובנכסים", "מועטים", "הבנות", "יזונו", "והבנים", "יחזרו", "על", "הפתחים", "אדמון", "אומר", "בשביל", "שאני", "זכר", "הפסדתי", "אמר", "רבן", "גמליאל", "רואה", "אני", "את", "דברי", "אדמון:"]
def paragraph3 : List String := ["גמ׳", "מאי", "קאמר", "אמר", "אביי", "ה\"ק", "בשביל", "שאני", "זכר", "וראוי", "לעסוק", "בתורה", "הפסדתי"]
def paragraph4 : List String := ["אמר", "ליה", "רבא", "מאן", "דעסיק", "בתורה", "הוא", "דירית", "מאן", "דלא", "עסיק", "בתורה", "לא", "ירית", "אלא", "אמר", "רבא", "הכי", "קאמר", "בשביל", "שאני", "זכר", "וראוי", "לירש", "בנכסים", "מרובין", "הפסדתי", "בנכסים", "מועטין:"]

def words : List String := paragraph2 ++ paragraph3 ++ paragraph4
abbrev sonsInherit (large : Bool) := large
abbrev loses (male large : Bool) := male && !large

def inPassage (p : Person) : Bool :=
  if p = «admon» then decide ((words.drop 1).take 1 = ["אדמון"]) else
  if p = «rabban-gamliel» then decide ((words.drop 32).take 1 = ["גמליאל"]) else
  if p = «abaye» then decide ((words.drop 42).take 1 = ["אביי"]) else
  if p = «rava» then decide ((words.drop 53).take 1 = ["רבא"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «admon» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 9).take 15 = ["בזמן", "שהנכסים", "מרובין", "הבנים", "יורשים", "והבנות", "נזונות", "ובנכסים", "מועטים", "הבנות", "יזונו", "והבנים", "יחזרו", "על", "הפתחים"]) ∧
    (sonsInherit l = false ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (l : Bool) :
    (inPassage «admon» = true ∧
     inPassage «rabban-gamliel» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rava» = true ∧
     (words.drop 44).take 7 = ["בשביל", "שאני", "זכר", "וראוי", "לעסוק", "בתורה", "הפסדתי"] ∧
     (words.drop 73).take 7 = ["וראוי", "לירש", "בנכסים", "מרובין", "הפסדתי", "בנכסים", "מועטין:"]) ∧
    (loses true l = true ↔ l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.AdmonMaleLoss
