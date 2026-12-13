import VerifiedTalmud.Catalog
/-! 64b:16. Fix actions within the scope of Rav’s principle and vary only privacy. -/
namespace Talmud.PrivateAppearance
open Catalog

def excluded (p : Person) (appearance publicPlace : Bool) := appearance = true ∧ (publicPlace = true ∨ p = «rav»)
theorem invariant (x a b : Bool) : excluded «rav» x a ↔ excluded «rav» x b := by simp [excluded]
theorem counterexample : ∃ a, excluded «rav» a false ∧ ¬ (a = true ∧ false = true) := by
  exact ⟨true,by simp [excluded]⟩

end Talmud.PrivateAppearance
