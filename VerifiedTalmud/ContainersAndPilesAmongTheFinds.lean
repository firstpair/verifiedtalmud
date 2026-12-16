import VerifiedTalmud.Catalog
/-! 24b:12. Both a vessel and a pouch are listed on their own as well as with the relevant contents. The final two examples specify piles. The test records membership in these quoted examples alone. -/
namespace Talmud.ContainersAndPilesAmongTheFinds
open Catalog

def words : List String := ["מתני׳", "ואלו", "חייב", "להכריז", "מצא", "פירות", "בכלי", "או", "כלי", "כמות", "שהוא", "מעות", "בכיס", "או", "כיס", "כמות", "שהוא", "צבורי", "פירות", "צבורי", "מעות"]

abbrev announce546 (container contents pile : Bool) := container || (contents && pile)

theorem textualCase (c : Bool) :
    ((words.drop 4).take 13 = ["מצא", "פירות", "בכלי", "או", "כלי", "כמות", "שהוא", "מעות", "בכיס", "או", "כיס", "כמות", "שהוא"]) ∧
    (announce546 true c false = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (p : Bool) :
    ((words.drop 17).take 4 = ["צבורי", "פירות", "צבורי", "מעות"]) ∧
    (announce546 false true p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.ContainersAndPilesAmongTheFinds
