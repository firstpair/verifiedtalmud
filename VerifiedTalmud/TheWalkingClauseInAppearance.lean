import VerifiedTalmud.Catalog
/-! 4a:13. In the second exposition let listed mean membership in one of the four preceding categories. The question introduces Rava’s further example but the page ends before its identification. Test only the structure of the stated exemption. -/
namespace Talmud.TheWalkingClauseInAppearance
open Catalog

def words : List String := ["והחיגר", "והסומא", "וחולה", "והזקן:", "תנו", "רבנן", "(שמות", "כג,", "יד)", "רגלים", "פרט", "לבעלי", "קבין", "דבר", "אחר", "רגלים", "פרט", "לחיגר", "ולחולה", "ולסומא", "ולזקן", "ולשאינו", "יכול", "לעלות", "ברגליו", "ושאינו", "יכול", "לעלות", "ברגליו", "לאתויי", "מאי", "אמר", "רבא", "לאתויי"]

abbrev exempt (listed unable : Bool) := listed || unable

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 32).take 1 = ["רבא"]) else
  false

theorem textualCase (l u : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 9 = ["פרט", "לחיגר", "ולחולה", "ולסומא", "ולזקן", "ולשאינו", "יכול", "לעלות", "ברגליו"]) ∧
    (exempt l u ≠ l ↔ l = false ∧ u = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases u <;> decide

theorem consequence (l : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 25).take 9 = ["ושאינו", "יכול", "לעלות", "ברגליו", "לאתויי", "מאי", "אמר", "רבא", "לאתויי"]) ∧
    (exempt l true = true ∧ exempt l false = l) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.TheWalkingClauseInAppearance
