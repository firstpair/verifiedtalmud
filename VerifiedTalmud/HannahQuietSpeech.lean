import VerifiedTalmud.Catalog

/-!
SOURCE: Yoma 73a:18. Hannah’s prayer illustrates articulation distinct from loudness and mere thought.
MODEL: Use a self-hearing threshold and a higher public threshold to model the translated distinction. No physical sound levels assumed.
-/
namespace Talmud.HannahQuietSpeech
open Catalog

def test (v : Person) (a b x : Nat) := v=«hannah» ∧ (a≤x ∧ x<b)

theorem criterion (a b : Nat) :
    (∃ x, test «hannah» a b x) ↔ a<b := by
  constructor
  · rintro ⟨x,h⟩
    simp [test] at h
    omega
  · intro h
    exact ⟨a,rfl,Nat.le_refl _,h⟩

theorem boundary (a b x : Nat) (h : test «hannah» a b x) :
    (¬test «hannah» a b (x+1) ↔ x+1=b) ∧ (test «hannah» a b a) := by
  simp [test] at * <;> grind

end Talmud.HannahQuietSpeech
