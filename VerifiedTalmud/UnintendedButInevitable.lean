import VerifiedTalmud.Catalog
/-! 50a:19. As Rabbi Shimon’s view, who permits an unintended act; the flags mark that the act is unintended and that it is inevitable. ר"ש is taken as Rabbi Shimon bar Yoḥai. Removing hair is inevitable, and Rabbi Shimon agrees that an inevitable result is forbidden. -/
namespace Talmud.UnintendedButInevitable
open Catalog

def words : List String := ["במאי", "אוקימתא", "להא", "דשרי", "כר\"ש", "אימא", "סיפא", "אבל", "לא", "יחוף", "בהם", "שערו", "ואי", "ר\"ש", "משרא", "קשרי", "דתנן"]

abbrev permitted (unintended inevitable : Bool) : Bool := unintended && !inevitable

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["כר\"ש"]) else
  false

theorem textualCase (i : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 4 = ["במאי", "אוקימתא", "להא", "דשרי"]) ∧
    (permitted true false = true ∧ permitted false i = false) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

theorem consequence (u : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 7).take 5 = ["אבל", "לא", "יחוף", "בהם", "שערו"]) ∧
    (permitted true true = false ∧ permitted u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.UnintendedButInevitable
