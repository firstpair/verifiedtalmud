import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 42a:4. Rabbi Yehuda distinguishes large animals from small ones in judging an external rumen tear.
MODEL: Use integer subdivisions of a handbreadth with size fixed separately. Compare the large-animal test against the majority test without deriving a size cutoff.
-/
namespace Talmud.RumenTearThreshold
open Catalog

def test (v : Person) (l : Prop) (t n h : Nat) := v=«rabbi-yehudah-b-ilai» ∧ (0<h ∧ t≤n ∧ ((l ∧ h≤t) ∨ (¬l ∧ n<2*t)))

theorem criterion (t n h : Nat) (hh : 0<h) (ht : t≤n) :
    test «rabbi-yehudah-b-ilai» True t n h ∧ ¬test «rabbi-yehudah-b-ilai» False t n h ↔ h≤t ∧ 2*t≤n := by
  simp [test] at * <;> grind

theorem boundary (n h : Nat) (hh : 0<h) :
    (∀ t, test «rabbi-yehudah-b-ilai» True t n h → test «rabbi-yehudah-b-ilai» False t n h) ↔ n<2*h := by
  constructor
  · intro q
    have r := q h
    simp [test] at r
    omega
  · intro q t k
    simp [test] at *
    omega

end Talmud.RumenTearThreshold
