import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 109b:3-6. Rav Ashi initially reads a quarter of the owner’s two-thirds as a sixth of the whole.
MODEL: Twelve equal units per yield block. Assume the owner initially keeps half and later pays a third to a sharecropper. Leave the challenge to that premise open.
-/
namespace Talmud.DepartingPlanter
open Catalog

def test (v : Person) (block payout : Nat) := v=«rav-ashi» ∧ 4*payout=8*block

theorem preserve (n p : Nat) :
    test «rav-ashi» n p ↔ 6*n+4*n+p=12*n := by
  simp [test] at * <;> omega

theorem loss (n p : Nat) (h : test «rav-ashi» n p) :
    3*n-p=n ∧ (3*n=p ↔ n=0) := by
  simp [test] at * <;> omega

end Talmud.DepartingPlanter
