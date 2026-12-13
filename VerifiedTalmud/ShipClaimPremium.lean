import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 97a:8-9. Rav permits choosing between rent and depreciation while Samuel limits the claim to depreciation.
MODEL: For the two settings separated by Rav Pappa, hold the numerical data fixed and assume selection of the larger recovery. Do not treat the settings as identical.
-/
namespace Talmud.ShipClaimPremium
open Catalog

def test (v : Person) (r d x : Nat) := (v=«rav» ∧ x=max r d) ∨ (v=«shmuel-(amora)» ∧ x=d)

theorem criterion (r d x y : Nat) (q : test «rav» r d x) (k : test «shmuel-(amora)» r d y) :
    y≤x ∧ x-y=r-d := by
  simp [test, «rav», «shmuel-(amora)»] at * <;> omega

theorem boundary (r d x y : Nat) (q : test «rav» r d x) (k : test «shmuel-(amora)» r d y) :
    (x=y ↔ r≤d) ∧ (x=r ↔ y≤r) := by
  simp [test, «rav», «shmuel-(amora)»] at * <;> omega

end Talmud.ShipClaimPremium
