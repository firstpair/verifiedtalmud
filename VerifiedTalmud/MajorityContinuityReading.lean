import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 44a:14-15. Rav Shisha son of Rav Idi reconciles two reports from Shmuel by distinguishing continuity of attachment.
MODEL: Isolate the favorable majority-detachment case only. Model continuous residue by c, and quantify detached and remaining shares in common positive units, excluding total separation.
-/
namespace Talmud.MajorityContinuityReading
open Catalog

def test (v w : Person) (c : Prop) (d r : Nat) := v=«rav-shesha-b-rav-idi» ∧ w=«shmuel-(amora)» ∧ (c ∧ 0<r ∧ r<d)

theorem criterion (d r : Nat) (c : Prop) (h : test «rav-shesha-b-rav-idi» «shmuel-(amora)» c d r) :
    3≤d+r ∧ 2*r<d+r ∧ ¬test «rav-shesha-b-rav-idi» «shmuel-(amora)» c r d := by
  simp [test,«rav-shesha-b-rav-idi»,«shmuel-(amora)»] at * <;> grind

theorem boundary (d n : Nat) :
    test «rav-shesha-b-rav-idi» «shmuel-(amora)» True d (n-d) ↔ d<n ∧ n<2*d := by
  simp [test,«rav-shesha-b-rav-idi»,«shmuel-(amora)»] at * <;> omega

end Talmud.MajorityContinuityReading
