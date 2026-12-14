import VerifiedTalmud.Catalog

/-!
SOURCE: Nazir 49b:4. The stated cases cancel previous days and allow counting again only after purification.
MODEL: Take the first eligible counting instant as a parameter, using elapsed full days and no credit before it. Do not assume the seventh day automatically completes purification.
-/
namespace Talmud.NazirResetWindow
open Catalog

def test (s t n : Nat) := n=t-s

theorem criterion (s t n : Nat) (q : test s t n) :
    0<n ↔ s<t := by
  simp [test] at * <;> grind

theorem boundary (s t n x : Nat) (q : test s t n) (k : 0<x) :
    test s (t+x) (n+x) ↔ s≤t := by
  simp [test] at * <;> grind

end Talmud.NazirResetWindow
