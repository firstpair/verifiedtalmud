import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 21b:2-3. Rav Huna’s condition on testimony before signing is challenged by a report in Rava’s name about earlier drafting.
MODEL: Compare the two timing constraints as raised in the objection. In the three-judge case take drafting d strictly before signing s, with testimony at t. Exclude simultaneous testimony and drafting for the strict comparison.
-/
namespace Talmud.ConfirmationSigningSequence
open Catalog

def test (v : Person) (d s t : Nat) := d<s ∧ (v=«rav-huna» ∧ t<s ∨ v=«rava» ∧ t<d)

theorem criterion (d s t : Nat) (q : d≠t) :
    test «rav-huna» d s t ∧ ¬test «rava» d s t ↔ d<t ∧ t<s := by
  simp [test,«rav-huna»,«rava»] at * <;> grind

theorem boundary (d s u t : Nat) (q : test «rava» d s t) :
    test «rav-huna» d s (t+u) ∧ ¬test «rava» d s (t+u) ↔ d-t≤u ∧ u<s-t := by
  simp [test,«rav-huna»,«rava»] at * <;> grind

end Talmud.ConfirmationSigningSequence
