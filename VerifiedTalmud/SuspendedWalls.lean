import VerifiedTalmud.Catalog

namespace Talmud.SuspendedWalls
open Catalog

/- SOURCE: Eruvin 86b:5–7.
MODELING: Consider a sukkah wall descending from a roof, height measured from the ground. Fix a minimum hanging length of ten and test the lower gap. Do not transfer the result to courtyard partitions. -/

def valid (p : Option Person) (height length : Nat) :=
  10≤length ∧ length≤height ∧ (p=some «rabbi-yose-b-chalafta» ∨ height-length<3)

theorem gap (h n : Nat) : (valid (some «rabbi-yose-b-chalafta») h n ∧ ¬valid none h n) ↔ 10≤n ∧ n+3≤h := by
  simp [valid] <;> omega

theorem height (h : Nat) : (∃ n, valid (some «rabbi-yose-b-chalafta») h n ∧ ¬valid none h n) ↔ 13≤h := by
  simp only [gap]
  constructor
  · rintro ⟨n,h⟩; omega
  · intro k; exact ⟨10,by omega⟩

end Talmud.SuspendedWalls
