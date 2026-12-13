import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 42b:3-5. A proposed uniform attribution to Rabbi Shimon is rejected for a reading with both clauses after trial.
MODEL: Encode the two attempted readings, not two teachings of Rabbi Shimon. Track prior adjudication in each clause and whether the first shares his attribution with the second.
-/
namespace Talmud.DoublePaymentClauses
open Catalog

def test (v : Person) (a b u : Prop) := v=«shimon-bar-yochai» ∧ (a ∧ ((¬b ∧ u) ∨ (b ∧ ¬u)))

theorem criterion (a b u : Prop) (h : test «shimon-bar-yochai» a b u) :
    (a ↔ b) ↔ ¬u := by
  simp [test] at * <;> grind

theorem boundary (a b u : Prop) (h : test «shimon-bar-yochai» a b u) :
    test «shimon-bar-yochai» a (¬b) (¬u) ∧ ¬test «shimon-bar-yochai» a b (¬u) := by
  simp [test] at * <;> grind

end Talmud.DoublePaymentClauses
