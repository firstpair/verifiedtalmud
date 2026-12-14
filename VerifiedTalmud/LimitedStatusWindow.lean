import VerifiedTalmud.Catalog

/-!
SOURCE: Niddah 52a:2-4. The Mishnah sets the beginning of full obligations and a narrower period of additional eligibility for the son.
MODEL: Take the two maturity events as ordered indices, the latter excluded. Isolate the temporal condition only.
-/
namespace Talmud.LimitedStatusWindow
open Catalog

def test (s e t : Nat) := s≤t ∧ t<e

theorem criterion (s e t d : Nat) (h : test s e t) :
    test s e (t+d) ↔ d<e-t := by
  simp [test] at * <;> grind

theorem boundary (s e t u : Nat) (h : test s e t) (q : t≤u) :
    (¬test s e u ↔ e≤u) ∧ s≤u := by
  simp [test] at * <;> grind

end Talmud.LimitedStatusWindow
