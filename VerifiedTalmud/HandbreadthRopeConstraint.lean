import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 5:3:4. Rabbi Zeira addresses the hand and neck ends of the stated handbreadth restriction.
MODEL: Read this as testing each end separately, with a common positive threshold in discrete subdivisions. No practical method or treatment of intermediate slack is inferred.
-/
namespace Talmud.HandbreadthRopeConstraint
open Catalog

def test (v : Person) (a b h : Nat) := v=«rav-zera» ∧ (a<h ∧ b<h)

theorem criterion (a b h : Nat) (q : test «rav-zera» a b h) :
    a+b+2≤2*h := by
  simp [test] at * <;> grind

theorem boundary (a b h x : Nat) (q : test «rav-zera» a b h) (r : x≤a) :
    test «rav-zera» (a-x) (b+x) h ↔ x<h-b := by
  simp [test] at * <;> grind

end Talmud.HandbreadthRopeConstraint
