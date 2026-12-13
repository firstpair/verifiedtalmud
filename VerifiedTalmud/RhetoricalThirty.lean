import VerifiedTalmud.Catalog

/-!
SOURCE: Chullin 98a:15-16. Rabbi Ḥiyya asks whether the mixture has even thirty. The reply calls this rhetorical.
MODEL: Test the inference from a negative example to a sharp thirtyfold threshold. A candidate threshold greater than the observed ratio also explains rejection.
-/
namespace Talmud.RhetoricalThirty
open Catalog

def test (v : Person) (ratio threshold : Nat) := v=«rabbi-chiyya» ∧ ratio<30 ∧ ratio<threshold

theorem criterion (r t : Nat) (h : test «rabbi-chiyya» r t) :
    test «rabbi-chiyya» r (t+1) ∧ test «rabbi-chiyya» r 30 := by
  simp [test] at * <;> grind

theorem boundary (t : Nat) :
    (∀ r, r<30 → test «rabbi-chiyya» r t) ↔ 30≤t := by
  constructor
  · intro h
    have q := h 29 (by decide)
    simp [test] at q <;> omega
  · intro h r k
    simp [test] <;> omega

end Talmud.RhetoricalThirty
