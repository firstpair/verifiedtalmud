import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 6b:6-7. Rav Nahman and Rav Sheshet in the first formulation of the public impurity dispute.
MODEL: Test use of an impure priest when one is present, with counts of pure priests in the assigned and outside families. For the overriding view assume any available outside substitute can be obtained. This excludes the alternative tradition.
-/
namespace Talmud.PublicPriestSearch
open Catalog

def test (v : Person) (a b : Nat) := a=0 ∧ (v=«rav-nachman-b-yaakov» ∨ v=«rav-sheshet» ∧ b=0)

theorem criterion (a b : Nat) :
    test «rav-nachman-b-yaakov» a b ∧ ¬test «rav-sheshet» a b ↔ a=0 ∧ 0<b := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

theorem boundary (a b x : Nat) (h : x≤b) :
    (test «rav-sheshet» (a+x) (b-x) ↔ test «rav-sheshet» a b) ∧ (test «rav-nachman-b-yaakov» (a+x) (b-x) ↔ test «rav-nachman-b-yaakov» a b ∧ x=0) := by
  simp [test,«rav-nachman-b-yaakov»,«rav-sheshet»] at * <;> grind

end Talmud.PublicPriestSearch
