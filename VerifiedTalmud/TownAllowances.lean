import VerifiedTalmud.Catalog
/-! 55b:1–4. Use a common integral subdivision for the two positive allowances. Test only the gap allowed between two towns. No rounding is imposed on the karpef unit. -/
namespace Talmud.TownAllowances
open Catalog

def reach (who : Person) (unit gap : Nat) :=
  gap ≤ if who = «rav-huna» then unit + unit else unit

theorem disagreement (u g : Nat) :
    reach «rav-huna» u g ∧ ¬ reach «rav-hiyya-b-rav» u g ↔ u < g ∧ g ≤ 2*u := by
  simp [reach,show «rav-hiyya-b-rav» ≠ «rav-huna» by decide]
  omega

theorem exactExtra (u : Nat) : (∃ g, reach «rav-huna» u g ∧ ¬ reach «rav-hiyya-b-rav» u g) ↔ 0 < u := by
  simp only [disagreement]
  exact ⟨fun ⟨g,h⟩ => by omega, fun h => ⟨u+1,by omega⟩⟩

theorem leastUnit (g u : Nat) : reach «rav-huna» u g ↔ (g+1)/2 ≤ u := by
  simp [reach]
  omega

end Talmud.TownAllowances
