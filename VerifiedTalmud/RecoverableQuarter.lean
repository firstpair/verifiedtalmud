import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 101b:1-3. Rava contrasts retained appearance with a quarter-log recoverable by washing. The reply limits the latter case.
MODEL: Use integral measures and bounded absorption loss for that example alone.
-/
namespace Talmud.RecoverableQuarter
open Catalog

def test (v : Person) (quarter absorbed loss : Nat) := v=«rava» ∧ quarter≤absorbed-loss

theorem margin (q a l : Nat) (h : 0<q) :
    test «rava» q a l ↔ q+l≤a := by
  simp [test] at * <;> omega

theorem separate (q l : Nat) (h : 0<q) :
    ¬test «rava» q q l ↔ 0<l := by
  simp [test] at * <;> omega

end Talmud.RecoverableQuarter
