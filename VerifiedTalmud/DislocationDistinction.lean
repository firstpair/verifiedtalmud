import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 57a:9. Rav distinguishes dislocation from severance in the exchange about a bird.
MODEL: Audit a batch of birds with these conditions only. Separate dislocation alone, severance alone and sound birds.
-/
namespace Talmud.DislocationDistinction
open Catalog

def test (v : Person) (sound displaced severed fit total : Nat) := v=«rav» ∧ sound+displaced=fit ∧ fit+severed=total

theorem criterion (s d x f t : Nat) (h : test «rav» s d x f t) :
    s<f ∧ f<t ↔ 0<d ∧ 0<x := by
  simp [test] at * <;> grind

theorem boundary (s d x f t : Nat) (k : Nat) (h : test «rav» s d x f t) :
    test «rav» s (d+k) (x-k) (f+k) t ↔ k≤x := by
  simp [test] at * <;> grind

end Talmud.DislocationDistinction
