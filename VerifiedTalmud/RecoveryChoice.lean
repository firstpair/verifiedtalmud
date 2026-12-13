import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 111b:2-3. Rav Ḥisda allows the owner to collect from either party before despair. The exemption is placed afterward.
MODEL: Compare the two alternative routes before despair, allowing a single full collection, not cumulative recovery.
-/
namespace Talmud.RecoveryChoice
open Catalog

def test (v : Person) (loss first second : Nat) := v=«rav-chisda» ∧ (first=loss ∧ second=0 ∨ first=0 ∧ second=loss)

theorem conserve (l a b : Nat) (h : test «rav-chisda» l a b) :
    a+b=l ∧ min a b=0 := by
  simp [test] at * <;> omega

theorem alternatives (l a b : Nat) (h : test «rav-chisda» l a b) :
    test «rav-chisda» l b a ∧ (a=b ↔ l=0) := by
  simp [test] at * <;> omega

end Talmud.RecoveryChoice
