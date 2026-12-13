import VerifiedTalmud.Catalog

/-!
SOURCE: Berakhot 3b:29. David rises immediately at the midnight signal and studies until dawn.
MODEL: Assume an uninterrupted interval in elapsed time units, with dawn excluded and no claim about the signal’s mechanism.
-/
namespace Talmud.DavidLyreInterval
open Catalog

def test (v : Person) (m d t : Nat) := v=«king-david» ∧ (m≤t ∧ t<d)

theorem criterion (m d t : Nat) (q : test «king-david» m d t) :
    (t-m)+(d-t)=d-m ∧ 0<d-t := by
  simp [test] at * <;> grind

theorem boundary (m d t : Nat) (q : test «king-david» m d t) :
    ¬test «king-david» m d (t+1) ↔ d=t+1 := by
  simp [test] at * <;> grind

end Talmud.DavidLyreInterval
