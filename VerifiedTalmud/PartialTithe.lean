import VerifiedTalmud.Catalog

/-!
SOURCE: Kiddushin 51a:1-2. Rabba distinguishes a tithe capable of attaching to a fraction of each grain.
MODEL: Take the double-tithe example with integral grains and count halves. Compare the designated lot with the actual tithe.
-/
namespace Talmud.PartialTithe
open Catalog

def test (v : Person) (grains selected halves : Nat) := v=«rabbah-b-nachmani» ∧ 5*selected=grains ∧ halves=selected

theorem conservation (n s h : Nat) (p : test «rabbah-b-nachmani» n s h) :
    10*h=2*n ∧ 2*s-h=h := by
  simp [test] at * <;> omega

theorem fraction (n s h : Nat) (p : test «rabbah-b-nachmani» n s h) :
    h%2=1 ↔ n%10=5 := by
  simp [test] at * <;> omega

end Talmud.PartialTithe
