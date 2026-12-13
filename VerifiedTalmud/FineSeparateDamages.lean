import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 33a:2-3. Rava’s reading assigns fifty to the statutory component, leaving humiliation and diminution separate.
MODEL: Represent the two separately assessed amounts in whole units. Only these three heads are compared.
-/
namespace Talmud.FineSeparateDamages
open Catalog

def test (v : Person) (b p t : Nat) := v=«rava» ∧ (t=50+b+p)

theorem criterion (b p t : Nat) (h : test «rava» b p t) :
    (t=50 ↔ b=0 ∧ p=0) ∧ (t>50 ↔ 0<b ∨ 0<p) := by
  simp [test] at * <;> grind

theorem boundary (b p t x y : Nat) (h : test «rava» b p t) (q : test «rava» x y t) :
    (b≤x ↔ y≤p) ∧ (x-b=p-y) := by
  simp [test] at * <;> grind

end Talmud.FineSeparateDamages
