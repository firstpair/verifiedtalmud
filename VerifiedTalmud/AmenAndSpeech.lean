import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 4:8:5. Rabbi Meir uses ability to answer Amen while one unnamed alternative uses speech.
MODEL: Compare ordered milestones, assuming speech no later than the informed synagogue response. Do not allocate birth or speech to one of the paired speakers.
-/
namespace Talmud.AmenAndSpeech
open Catalog

def test (v : Person) (s a t : Nat) := v=«rabbi-meir» ∧ (s≤a ∧ a≤t)

theorem criterion (s a t : Nat) (h : s≤a) :
    s≤t ∧ ¬test «rabbi-meir» s a t ↔ s≤t ∧ t<a := by
  simp [test] at * <;> grind

theorem boundary (s a : Nat) (h : s≤a) :
    (∀ t, s≤t → test «rabbi-meir» s a t) ↔ s=a := by
  constructor
  · intro q
    have k := q s (by omega)
    simp [test] at k
    omega
  · simp [test] <;> grind

end Talmud.AmenAndSpeech
