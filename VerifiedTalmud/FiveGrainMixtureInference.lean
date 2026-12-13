import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 36b:19-20. Rav and Samuel distinguish a grain food from a food containing grain.
MODEL: Track the nourishment blessing only. p means pure grain and g some grain. Both reports include the pure case. The added report x covers mixtures.
-/
namespace Talmud.FiveGrainMixtureInference
open Catalog

def test (v w : Person) (x p g n : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ ((p → g) ∧ (p → n) ∧ (x ∧ g → n))

theorem criterion (p g n : Prop) :
    test «rav» «shmuel-(amora)» False p g n ∧ ¬test «rav» «shmuel-(amora)» True p g n ↔ ¬p ∧ g ∧ ¬n := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (x p : Prop) :
    (test «rav» «shmuel-(amora)» x p True True ∧ test «rav» «shmuel-(amora)» x p True False) ↔ ¬x ∧ ¬p := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.FiveGrainMixtureInference
