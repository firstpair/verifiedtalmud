import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 115b:15. Rabbi Ḥiyya as reported by Shmuel contrasts drinking wine at a sela per log with sprinkling wine at two.
MODEL: Use linear prices and whole log units from this comparison alone.
-/
namespace Talmud.FragrantWinePrice
open Catalog

def test (v : Person) (drink scent value : Nat) := v=«rabbi-chiyya» ∧ value=drink+2*scent

theorem premium (d s v : Nat) (h : test «rabbi-chiyya» d s v) :
    v-(d+s)=s ∧ v≤2*(d+s) := by
  simp [test] at * <;> omega

theorem unique (d s v x y : Nat) (h : test «rabbi-chiyya» d s v) (k : test «rabbi-chiyya» x y v) (e : d+s=x+y) :
    d=x ∧ s=y := by
  simp [test] at * <;> omega

end Talmud.FragrantWinePrice
