import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Terumot 7:1:10. Rabbi Ezra challenges a temporal separation of two obligations.
MODEL: Contrast a liability arising only at step one with one recurring through step n. Ask whether an additional payment arising at step k falls within both obligations.
-/
namespace Talmud.RepeatedLiabilityTiming
open Catalog

def test (v : Person) (r : Prop) (k n : Nat) := v=«rabbi-ezra» ∧ (0<k ∧ k≤n ∧ (r ∨ k=1))

theorem criterion (k n : Nat) :
    test «rabbi-ezra» True k n ∧ ¬test «rabbi-ezra» False k n ↔ 1<k ∧ k≤n := by
  simp [test] at * <;> grind

theorem boundary (k n : Nat) (_h : test «rabbi-ezra» True k n) :
    test «rabbi-ezra» True (k+1) n ↔ k<n := by
  simp [test] at * <;> grind

end Talmud.RepeatedLiabilityTiming
