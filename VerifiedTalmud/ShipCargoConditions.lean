import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 79a:15-16. Rabbi Natan preserves the current payment position after loss, and the Gemara challenges mixed contract forms.
MODEL: For a specified ship and generic wine test the proposed refund, and for a generic ship and specified wine the proposed payment. Other forms receive no additional constraints here.
-/
namespace Talmud.ShipCargoConditions
open Catalog

def test (v : Person) (s g p : Prop) := v=«rabbi-natan-habavli» ∧ ((s ∧ ¬g → ¬p) ∧ (¬s ∧ g → p))

theorem criterion (s g : Prop) :
    test «rabbi-natan-habavli» s g True ∧ test «rabbi-natan-habavli» s g False ↔ (s ↔ g) := by
  simp [test] at * <;> grind

theorem boundary (s g p : Prop) (q : ¬test «rabbi-natan-habavli» s g p) :
    test «rabbi-natan-habavli» s g (¬p) ∧ ¬(s ↔ g) ∧ (s ↔ p) := by
  simp [test] at * <;> grind

end Talmud.ShipCargoConditions
