import VerifiedTalmud.Catalog

/-!
SOURCE: Shevuot 23b:14-17. Rav and Shmuel join Rabbi Yohanan in answering the Sinai objection with a mixed oath.
MODEL: For the already forbidden item compare explicit naming alone to the inclusive solution, where the oath also reaches permitted food. Hold consumption fixed.
-/
namespace Talmud.MixedOathSinai
open Catalog

def test (v w : Person) (r i n : Prop) := v=«rav» ∧ w=«shmuel-(amora)» ∧ (i ∧ (r → n))

theorem criterion (i n : Prop) :
    test «rav» «shmuel-(amora)» False i n ∧ ¬test «rav» «shmuel-(amora)» True i n ↔ i ∧ ¬n := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

theorem boundary (r i : Prop) :
    test «rav» «shmuel-(amora)» r i True ∧ ¬test «rav» «shmuel-(amora)» r i False ↔ i ∧ r := by
  simp [test,«rav»,«shmuel-(amora)»] at * <;> grind

end Talmud.MixedOathSinai
