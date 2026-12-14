import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 81a:5-8. Shmuel infers from Rabbi Meir’s apparently redundant rule that even a market buyer may be obligated.
MODEL: Formalize the proposed reading after the geographic and ownership exclusions. Flags denote domestic origin, eligible growing land, personal land ownership and acquisition of the produce by purchase. Other requirements are held fixed.
-/
namespace Talmud.MarketFruitOwnership
open Catalog

def test (v w : Person) (d g o p : Prop) := v=«shmuel-(amora)» ∧ w=«rabbi-meir» ∧ (d ∧ g ∧ (o ∨ p))

theorem criterion (d g o p : Prop) :
    test «shmuel-(amora)» «rabbi-meir» d g o p ∧ ¬test «shmuel-(amora)» «rabbi-meir» d g o False ↔ d ∧ g ∧ ¬o ∧ p := by
  simp [test,«shmuel-(amora)»,«rabbi-meir»] at * <;> grind

theorem boundary (d g o p : Prop) :
    test «shmuel-(amora)» «rabbi-meir» d g True p ↔ test «shmuel-(amora)» «rabbi-meir» d g o True := by
  simp [test,«shmuel-(amora)»,«rabbi-meir»] at * <;> grind

end Talmud.MarketFruitOwnership
