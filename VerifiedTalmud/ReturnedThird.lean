import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 132b:9. Rav Pappi initially proposes restricting the wife to her third even after a daughter’s share reverts.
MODEL: Test this provisional view alone against hypothetical collection from the reverted third, capped by that third.
-/
namespace Talmud.ReturnedThird
open Catalog

def test (v : Person) (part debt award : Nat) := v=«rav-pappi» ∧ award=part ∧ award+min part debt≤2*part

theorem difference (p d a : Nat) (h : test «rav-pappi» p d a) :
    a<p+min p d ↔ 0<p ∧ 0<d := by
  simp [test] at * <;> omega

theorem majority (p d a : Nat) (h : test «rav-pappi» p d a) :
    (2*a≤3*p ∧ 3*p<2*(p+min p d)) ↔ 0<p ∧ p<2*d := by
  simp [test] at * <;> omega

end Talmud.ReturnedThird
