import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 150b:8-9. Ameimar recognizes specifically pledged movables still extant under the marriage contract.
MODEL: Compare effective reservation with the prior real-property criterion. Flags mark retained land, explicit inclusion and continued existence.
-/
namespace Talmud.ExtantMovableReservation
open Catalog

def test (v : Person) (l i e : Prop) := v=«amemar» ∧ ((l ∨ i ∧ e))

theorem criterion (l i e : Prop) :
    test «amemar» l i e ∧ ¬test «amemar» l False e ↔ ¬l ∧ i ∧ e := by
  simp [test] at * <;> grind

theorem boundary (l i e : Prop) :
    test «amemar» l i False ∧ test «amemar» l False e ↔ l := by
  simp [test] at * <;> grind

end Talmud.ExtantMovableReservation
