import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Demai 2:1:6. Rav Hoshaya’s inference about the seller faces an exception involving compelled low-price sales.
MODEL: Within the definite-tithing case allow a Jewish seller with permission to sell untithed goods only if market pressure and special leave coincide. This tests the proposed counterexample.
-/
namespace Talmud.DemaiSellerCounterexample
open Catalog

def test (v : Person) (j p l : Prop) := v=«rav-hoshaya» ∧ (¬j ∨ p ∧ l)

theorem criterion (p l : Prop) :
    test «rav-hoshaya» True p l ∧ test «rav-hoshaya» False p l ↔ p ∧ l := by
  simp [test] at * <;> grind

theorem boundary (j p l : Prop) (q : test «rav-hoshaya» j p l) :
    ¬test «rav-hoshaya» j False l ∧ ¬test «rav-hoshaya» j p False ↔ j ∧ p ∧ l := by
  simp [test] at * <;> grind

end Talmud.DemaiSellerCounterexample
