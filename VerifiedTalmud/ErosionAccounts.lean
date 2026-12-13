import VerifiedTalmud.Catalog
/-! 6a:15. Compare Rav Sheshet and Rav Yosef on whether deterioration begins when merit delays the outcome. -/
namespace Talmud.ErosionAccounts
open Catalog

def words : List String := ["רב", "ששת", "סבר", "בין", "לרבי", "ובין", "לרבנן", "הויא", "מתנוונה", "ורב", "יוסף", "סבר", "לרבי", "הויא", "מתנוונה", "לרבנן", "לא", "הויא", "מתנוונה"]

def gradual (report : Person) (view : Option Person) :=
  report = «rav-sheshet» ∨ view = some «rabi»
theorem divergence (v : Option Person) : (gradual «rav-sheshet» v ∧ ¬ gradual «rav-yosef-b-chiyya» v) ↔ v ≠ some «rabi» := by
  have h : «rav-yosef-b-chiyya» ≠ «rav-sheshet» := by decide
  simp [gradual,h]
theorem rabbis : words[6]? = some "לרבנן" ∧ words[15]? = some "לרבנן" ∧
    words[16]? = some "לא" ∧ gradual «rav-sheshet» none ∧ ¬ gradual «rav-yosef-b-chiyya» none := by
  have h : «rav-yosef-b-chiyya» ≠ «rav-sheshet» := by decide
  simp [words,gradual,h]
theorem shared : gradual «rav-sheshet» (some «rabi») ∧ gradual «rav-yosef-b-chiyya» (some «rabi») := by simp [gradual]

end Talmud.ErosionAccounts
