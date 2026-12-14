import VerifiedTalmud.Catalog
/-! 23a:5. Compare Rabbi Yehuda’s anomaly criterion with the proposed reading of the first tanna. Assume no independent identifying feature. Vary only whether the embedded item in each find counts as unusual under the proposed criterion. -/
namespace Talmud.FoundObjectAnomalies
open Catalog

def words : List String := ["לימא", "כתנאי", "ר\"י", "אומר", "כל", "דבר", "שיש", "בו", "שינוי", "חייב", "להכריז", "כיצד", "מצא", "עיגול", "ובתוכו", "חרס", "ככר", "ובתוכו", "מעות", "מכלל", "דתנא", "קמא", "סבר", "הרי", "אלו", "שלו"]

abbrev announce (strict anomaly : Bool) := strict && anomaly

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 2).take 1 = ["ר\"י"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 4).take 7 = ["כל", "דבר", "שיש", "בו", "שינוי", "חייב", "להכריז"]) ∧
    (announce true a ≠ announce false a ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (cake loaf : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 13).take 6 = ["עיגול", "ובתוכו", "חרס", "ככר", "ובתוכו", "מעות"]) ∧
    (announce true cake ≠ announce true loaf ↔ cake ≠ loaf) := by
  refine ⟨by decide, ?_⟩
  cases cake <;> cases loaf <;> decide

end Talmud.FoundObjectAnomalies
