import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 91b:11. Rava selects the case requiring three inclusions for associated offerings.
MODEL: Treat each textual inclusion as covering one distinct offering. Test the count criterion only, without assuming that numerical fit alone proves identity.
-/
namespace Talmud.ThreeInclusions
open Catalog

def test (v : Person) (already outstanding : Nat) := v=«rava» ∧ already+outstanding=3

theorem criterion (a o : Nat) (h : test «rava» a o) :
    (a>0 ∧ o>0) ↔ (a=1 ∧ o=2) ∨ (a=2 ∧ o=1) := by
  simp [test] at * <;> grind

theorem boundary (a o k : Nat) (h : test «rava» a o) :
    test «rava» (a+k) (o-k) ↔ k≤o := by
  simp [test] at * <;> grind

end Talmud.ThreeInclusions
