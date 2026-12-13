import VerifiedTalmud.Catalog
/-! 24a:6–9. At the level of the five categories in the opening comparison, distinguish the four forms of service in Rav’s list from Levi’s addition. The later subcases of sprinkling are not counted separately. -/
namespace Talmud.AshService
open Catalog

inductive Service | sprinkling | incense | water | wine | ash deriving DecidableEq
open Service
def counts (p : Person) (s : Service) := decide (p = «levi-b-sisi» ∨ s ≠ ash)
theorem separates (s : Service) : counts «rav» s ≠ counts «levi-b-sisi» s ↔ s = ash := by
  cases s <;> decide
def tally (p : Person) (l : List Service) := (l.filter (counts p)).length
theorem difference (l : List Service) : tally «rav» l + l.count ash = tally «levi-b-sisi» l := by
  unfold tally
  induction l with
  | nil => simp
  | cons s t ih =>
    cases s <;> simp [counts,show «rav» ≠ «levi-b-sisi» by decide] at * <;> omega
theorem agree (l : List Service) : tally «rav» l = tally «levi-b-sisi» l ↔ ash ∉ l := by
  rw [← difference]; simp [List.count_eq_zero]

end Talmud.AshService
