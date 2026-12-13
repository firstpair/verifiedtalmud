import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Shabbat 6:2:12. Zeira’s report limits credit to one or two persons until three establish it for all.
MODEL: Compare breadth of accepted testimony in the historical rule alone. Counts refer to distinct reported recipients with no efficacy claim.
-/
namespace Talmud.AmuletWitnessBreadth
open Catalog

def test (v : Person) (observed claimed : Nat) := v=«rav-zera» ∧ 0<claimed ∧ (claimed≤observed ∨ 3≤observed)

theorem criterion (n : Nat) :
    (∀ k, 0<k → test «rav-zera» n k) ↔ 3≤n := by
  constructor
  · intro h
    have := h 3 (by decide)
    simp [test] at this <;> omega
  · intro h k p
    simp [test,h,p]

theorem boundary (n k : Nat) (_p : n<3) :
    test «rav-zera» (n+1) k ∧ ¬test «rav-zera» n k ↔ n<k ∧ (k=n+1 ∨ n=2) := by
  simp [test] at * <;> grind

end Talmud.AmuletWitnessBreadth
