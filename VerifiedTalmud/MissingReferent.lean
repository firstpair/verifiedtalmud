import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 92b:8-9. Rav Ashi rules out a liability clause referring only to inadvertence and compulsion.
MODEL: Compare two candidate groups for the reference. Treat liability language as requiring a possible subject and hold the ordinary exclusions fixed.
-/
namespace Talmud.MissingReferent
open Catalog

def test (v : Person) (explicit additional possibleLiability : Prop) := v=«rav-ashi» ∧ (explicit ∨ additional) ∧ (explicit → ¬possibleLiability)

theorem criterion (e a p : Prop) (h : test «rav-ashi» e a p) (k : p) :
    a ∧ ¬e := by
  simp [test] at * <;> grind

theorem boundary (e a : Prop) :
    (∃ p : Prop, test «rav-ashi» e a p ∧ p) ↔ ¬e ∧ a := by
  constructor
  · rintro ⟨p,h,k⟩
    exact (criterion e a p h k).symm
  · intro h
    exact ⟨True,by simp [test] at * <;> grind⟩

end Talmud.MissingReferent
