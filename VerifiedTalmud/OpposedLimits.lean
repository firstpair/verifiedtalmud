import VerifiedTalmud.Catalog

/-!
SOURCE: Eruvin 50b:13-14. The baraita supporting Shmuel requires the intersection of north and south limits.
MODEL: Use a linear coordinate with nonnegative displacements of the two placements up to two thousand cubits from home.
-/
namespace Talmud.OpposedLimits
open Catalog

def allowed (v : Person) (north south : Nat) (x : Int) :=
  v=«shmuel-(amora)» ∧ north≤2000 ∧ south≤2000 ∧
  (north:Int)-2000≤x ∧ x≤2000-(south:Int)

theorem immobile (n s : Nat) (h : allowed «shmuel-(amora)» n s 0) :
    (∀ x, allowed «shmuel-(amora)» n s x → x=0) ↔ n=2000 ∧ s=2000 := by
  constructor
  · intro k; have a:=k ((n:Int)-2000) (by simp [allowed] at *; omega); have b:=k (2000-(s:Int)) (by simp [allowed] at *; omega); omega
  · intro k x u; unfold allowed at *; omega

theorem symmetric (n s : Nat) (h : allowed «shmuel-(amora)» n s 0) :
    (∀ x, allowed «shmuel-(amora)» n s x ↔ allowed «shmuel-(amora)» n s (-x)) ↔ n=s := by
  constructor
  · intro k; have a:=k ((n:Int)-2000); have b:=k (2000-(s:Int)); simp [allowed] at *; omega
  · intro k x; simp [allowed]; omega

end Talmud.OpposedLimits
