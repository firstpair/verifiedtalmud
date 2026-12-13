import VerifiedTalmud.Catalog

/-!
SOURCE: Menachot 33b:4-5. Rav Yosef son of Rava reports a depth of one handbreadth invalidates placement. The cited support is deflected to two entrances sharing a frame.
MODEL: Measure both dimensions in tenths. Compare the thresholds independently in an illustrative configuration where recess depth does not exceed frame thickness.
-/
namespace Talmud.FrameAndRecess
open Catalog

def test (v : Person) (depth : Nat) := v=«rava» ∧ 10≤depth

theorem oneWay (d f : Nat) (h : d≤f) (k : test «rava» d) :
    10≤f ∧ d-10≤f-10 := by
  simp [test] at * <;> omega

theorem converse (f : Nat) :
    (∃ d e, d≤f ∧ e≤f ∧ test «rava» d ∧ ¬test «rava» e) ↔ 10≤f := by
  constructor
  · rintro ⟨d,e,h,k,p,q⟩; unfold test at p; omega
  · intro h; exact ⟨10,9,h,by omega,by simp [test],by simp [test]⟩

end Talmud.FrameAndRecess
