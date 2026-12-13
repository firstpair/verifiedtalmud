import VerifiedTalmud.Catalog
/-! 110a:4. The two transmission paths are alternatives. The contrast in recognition is internal to the saying. -/
namespace Talmud.TyreReports
open Catalog

def affirmative : List String := ["מכירין", "את", "ישראל", "ואת", "אביהם", "שבשמים"]
def negative : List String := ["מכירין", "את", "ישראל", "ולא", "את", "אביהן", "שבשמים"]

def route (a b : Person) := (a = «rabbi-abba-b-rav-yitzhak» ∧ b = «rav-chisda») ∨ (a = «rav-yehudah-b-yechezkel» ∧ b = «rav»)

theorem paired (a b : Person) (h : route a b) : a = «rabbi-abba-b-rav-yitzhak» ↔ b = «rav-chisda» := by
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

theorem determine (a b c : Person) (h : route a c) (k : route b c) : a = b := by
  have n : «rav-chisda» ≠ «rav» := by decide
  unfold route at h k
  grind

theorem verbalParallel : affirmative.take 3 = negative.take 3 := by decide

end Talmud.TyreReports
