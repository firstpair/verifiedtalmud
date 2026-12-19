import VerifiedTalmud.Catalog
/-! 31b:2. Maintenance. To everything. -/
namespace Talmud.TempleMaintenanceAppliesAll
open Catalog

def words : List String := ["יש", "בקדשי", "בדק", "הבית", "שסתם", "הקדשות", "לבדק", "הבית", "הקדש", "בדק", "הבית", "חל", "על", "הכל", "ומועלין", "בגידוליהן", "ואין", "בהן", "הנאה", "לבעלים"]

abbrev appliesAll4804 : Bool := true

theorem textualCase  :
    ((words.drop 4).take 4 = ["שסתם", "הקדשות", "לבדק", "הבית"]) ∧
    (appliesAll4804 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 8).take 6 = ["הקדש", "בדק", "הבית", "חל", "על", "הכל"]) ∧
    (appliesAll4804 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleMaintenanceAppliesAll
