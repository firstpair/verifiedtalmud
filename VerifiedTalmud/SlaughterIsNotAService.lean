import VerifiedTalmud.Catalog
/-! 42a:7–9. Slaughter is not a sacrificial service. The first flag is a service; the second a task that, like inspecting leprous marks, needs a priest though it is not a service. Rav Shisha son of Rav Idi compares it to inspecting leprous marks, which is not a service and yet needs a priest. -/
namespace Talmud.SlaughterIsNotAService
open Catalog

def paragraph7 : List String := ["ורב", "מאי", "שנא", "פרה", "דכתיב", "אלעזר", "וחוקה", "פרו", "נמי", "הא", "כתיב", "אהרן", "וחוקה"]
def paragraph8 : List String := ["שחיטה", "לאו", "עבודה", "היא", "אי", "הכי", "פרה", "נמי", "שאני", "פרה", "דקדשי", "בדק", "הבית", "היא"]
def paragraph9 : List String := ["ולאו", "כל", "דכן", "הוא", "אמר", "רב", "שישא", "בריה", "דרב", "אידי", "מידי", "דהוה", "אמראות", "נגעים", "דלאו", "עבודה", "היא", "ובעיא", "כהונה"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev needsPriest (isService likeLeprosyInspection : Bool) := isService || likeLeprosyInspection

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 4 = ["ורב", "מאי", "שנא", "פרה"]) else
  if p = «rav-shesha-b-rav-idi» then decide ((words.drop 31).take 6 = ["אמר", "רב", "שישא", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 13).take 4 = ["שחיטה", "לאו", "עבודה", "היא"]) ∧
    (needsPriest false false = false ∧ needsPriest true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rav-shesha-b-rav-idi» = true ∧
     (words.drop 37).take 9 = ["מידי", "דהוה", "אמראות", "נגעים", "דלאו", "עבודה", "היא", "ובעיא", "כהונה"]) ∧
    (needsPriest s true = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.SlaughterIsNotAService
