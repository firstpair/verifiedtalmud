import VerifiedTalmud.Catalog
/-! 9b:17. The Mishnah is read as a case involving an unmarried sister, the baraita as one involving a married woman. The latter case affects an existing marriage even without a child. The alternative takes both women to be married. Its further distinction continues on the next page. -/
namespace Talmud.TwoSettingsForIrreparableHarm
open Catalog

def words : List String := ["לא", "קשיא", "כאן", "באחותו", "פנויה", "כאן", "באשת", "איש", "ואי", "בעית", "אימא", "הא", "והא", "באשת", "איש", "ולא", "קשיא", "כאן"]

abbrev married575 (alternative baraita : Bool) := alternative || baraita

theorem textualCase (b : Bool) :
    ((words.drop 2).take 6 = ["כאן", "באחותו", "פנויה", "כאן", "באשת", "איש"]) ∧
    (married575 false b = true ↔ b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (a : Bool) :
    ((words.drop 11).take 4 = ["הא", "והא", "באשת", "איש"]) ∧
    (married575 a false = married575 a true ↔ a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TwoSettingsForIrreparableHarm
