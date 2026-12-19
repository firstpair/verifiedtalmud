import VerifiedTalmud.Catalog
/-! 12a:8. Hold other conditions fixed. For each listed kind compare a tied bundle and the same materials untied, taking the Mishnah’s stated change as effective. The wall provision includes bundles even before untying. The tests agree on untied materials in this limited classification. -/
namespace Talmud.TiedMaterialsOnRoofAndWalls
open Catalog

def words : List String := ["מתני׳", "חבילי", "קש", "וחבילי", "עצים", "וחבילי", "זרדין", "אין", "מסככין", "בהן", "וכולן", "שהתירן", "כשרות", "וכולן", "כשרות", "לדפנות:"]

inductive Material where
  | straw | wood | twigs
  deriving DecidableEq
def usable (m : Material) (roof tied : Bool) :=
  match m with
  | .straw | .wood | .twigs => !roof || !tied

theorem textualCase (m : Material) (roof : Bool) :
    ((words.drop 1).take 9 = ["חבילי", "קש", "וחבילי", "עצים", "וחבילי", "זרדין", "אין", "מסככין", "בהן"] ∧
     (words.drop 10).take 3 = ["וכולן", "שהתירן", "כשרות"]) ∧
    (usable m roof true ≠ usable m roof false ↔ roof = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases roof <;> decide

theorem consequence (m : Material) (tied : Bool) :
    ((words.drop 13).take 3 = ["וכולן", "כשרות", "לדפנות:"]) ∧
    (usable m false tied = true ∧ (usable m false tied = usable m true tied ↔ tied = false)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases tied <;> decide

end Talmud.TiedMaterialsOnRoofAndWalls
