import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 109b:2. Rav Pappa bar Shmuel proposes a quarter after Rava asks how a replacement can be paid.
MODEL: Treat the owner’s half as protected and allow a reserve for the replacement. Rava supplies a budget constraint, not a specified fee. Shares are exact integral units.
-/
namespace Talmud.DepartingPlanterBalance
open Catalog

def test (v : Person) (t o h p r : Nat) := t=2*o ∧ h=o ∧ (v=«rav-pappa-b-shmuel» ∧ 4*p=t ∨ v=«rava» ∧ o+p+r≤t)

theorem criterion (t o h p r : Nat) (q : test «rav-pappa-b-shmuel» t o h p r) :
    test «rava» t o h p r ↔ r≤p := by
  simp [test,«rav-pappa-b-shmuel»,«rava»] at * <;> grind

theorem boundary (t o h p r : Nat) (q : test «rav-pappa-b-shmuel» t o h p r) (k : 0<r) (j : test «rava» t o h p r) :
    p<h ∧ ¬test «rava» t o h h r := by
  simp [test,«rav-pappa-b-shmuel»,«rava»] at * <;> grind

end Talmud.DepartingPlanterBalance
