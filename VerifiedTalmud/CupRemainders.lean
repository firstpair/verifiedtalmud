import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 57b:9-11. Rav Ashi locates the exclusion in uncollected residue on the reading that retains all four cups.
MODEL: Compare the two explicit patterns of one or four cups used. Assume positive equal residual units in each collected cup and separate outside residue.
-/
namespace Talmud.CupRemainders
open Catalog

def test (v : Person) (used per outside credited excluded : Nat) := v=«rav-ashi» ∧ (used=1 ∨ used=4) ∧ credited=4*per ∧ excluded=outside

theorem difference (u p x c e : Nat) (h : test «rav-ashi» u p x c e) (k : 0<p) :
    (c=u*p ↔ u=4) ∧ (u=1 → c-u*p=3*p) := by
  unfold test at h; have hu:=h.2.1; cases hu <;> subst u <;> simp <;> omega

theorem reconstruct (u p x c e : Nat) (h : test «rav-ashi» u p x c e) :
    (c+e-x)/4=p ∧ c+e=4*p+x := by
  simp [test] at * <;> omega

end Talmud.CupRemainders
