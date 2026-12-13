import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Pesachim 7:7:1-2. The discussion restricts acceptance to impurity after entry into the vessel and discovery after presentation.
MODEL: Use strict temporal order for these events in the specified blood case.
-/
namespace Talmud.DiademTimingSequence
open Catalog

def test (e i p d : Nat) := e<i ∧ i≤p ∧ p<d

theorem criterion (e i p d : Nat) (h : test e i p d) :
    e+2≤d ∧ ¬test e e p d := by
  simp [test] at * <;> grind

theorem boundary (e i p d : Nat) (h : test e i p d) :
    d=e+2 ↔ i=e+1 ∧ p=i ∧ d=p+1 := by
  simp [test] at * <;> grind

end Talmud.DiademTimingSequence
