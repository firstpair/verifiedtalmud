import VerifiedTalmud.Catalog
/-! 18b:1. Distinguish identifying the plant from interpreting its name. -/
namespace Talmud.YomaPlantWord
open Catalog

def words : List String := ["והשחלים", "וחלגלוגות", "והביצים", "והגרגיר", "(מלכים", "ב", "ד,", "לט)", "ויצא", "אחד", "אל", "השדה", "ללקט", "אורות", "תנא", "משמיה", "דר'", "מאיר", "זה", "גרגיר", "אמר", "ר'", "יוחנן", "למה", "נקרא", "שמן", "אורות", "שמאירות", "את", "העינים"]

def citation (p : Person) := if p = «rabbi-meir» then words[19]? else if p = «rabbi-yochanan-b-napacha» then words[27]? else none
theorem functions : citation «rabbi-meir» = some "גרגיר" ∧ citation «rabbi-yochanan-b-napacha» = some "שמאירות" ∧
    words[13]? = some "אורות" ∧ words[13]? = words[26]? := by decide
theorem distinguish (p : Person) : citation p = some "שמאירות" ↔ p = «rabbi-yochanan-b-napacha» := by
  have a : words[19]? = some "גרגיר" := by decide
  have b : words[27]? = some "שמאירות" := by decide
  have d : «rabbi-meir» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [citation,a,b]
  grind

end Talmud.YomaPlantWord
