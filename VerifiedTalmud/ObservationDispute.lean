import VerifiedTalmud.Catalog

/-!
SOURCE: Avodah Zarah 26b:9. The Sages condition permission on observers. Rabbi Meir objects even in their presence.
MODEL: Compare the stated positions only, restricting the comparison to otherwise qualifying cases. No practical guidance.
-/
namespace Talmud.ObservationDispute
open Catalog

def test (v : Person) (observers : Nat) (permitted : Prop) := v=«rabbi-meir» ∧ (0<observers → ¬permitted)

theorem split (n : Nat) :
    ¬test «rabbi-meir» n (0<n) ↔ 0<n := by
  simp [test] at * <;> grind

theorem combined (a b : Nat) (p : Prop) :
    test «rabbi-meir» (a+b) p ↔ test «rabbi-meir» a p ∧ test «rabbi-meir» b p := by
  simp [test] at * <;> grind

end Talmud.ObservationDispute
