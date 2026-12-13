import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 110b:5-6. Shmuel’s listed cases compensate the appraised enhancement in money rather than in land.
MODEL: Assume independent appraisals and exact cash compensation, using a common unit and no offsets.
-/
namespace Talmud.CashEnhancement
open Catalog

def test (v : Person) (heir orphans buyers total : Nat) := v=«shmuel-(amora)» ∧ total=heir+orphans+buyers

theorem balance (h o b t x y : Nat) (k : test «shmuel-(amora)» h o b t) :
    test «shmuel-(amora)» h x y t ↔ x+y=o+b := by
  simp [test] at * <;> omega

theorem reserve (a b c t k : Nat) (p : test «shmuel-(amora)» a b c t) :
    test «shmuel-(amora)» (a+k) b (c-k) t ↔ k≤c := by
  simp [test] at * <;> omega

end Talmud.CashEnhancement
