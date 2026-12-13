import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 17a:12-16. The discussion forces Shmuel toward Rav’s slaughterhouse wording because the altar reading would stop transmission too early.
MODEL: Test the chain needed by Shmuel. Assume a third-degree liquid must transmit to a fourth while a fourth cannot produce a fifth. Rav’s narrow scope leaves these altar liquids subject to the ordinary degree limit.
-/
namespace Talmud.TempleLiquidCompatibility
open Catalog

def test (v w : Person) (s : Prop) (d : Nat) := v=«shmuel-(amora)» ∧ w=«rav» ∧ (¬s ∧ d<4)

theorem criterion (s : Prop) :
    (test «shmuel-(amora)» «rav» s 3 ∧ ¬test «shmuel-(amora)» «rav» s 4) ↔ ¬s := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

theorem boundary (s : Prop) (d : Nat) :
    (test «shmuel-(amora)» «rav» s d ∧ ¬test «shmuel-(amora)» «rav» s (d+1)) ↔ ¬s ∧ d=3 := by
  simp [test,«shmuel-(amora)»,«rav»] at * <;> grind

end Talmud.TempleLiquidCompatibility
