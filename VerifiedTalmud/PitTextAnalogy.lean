import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 46a:2-5. Abaye challenges Rabba’s inference from negative wording by comparing the covered pit.
MODEL: Test uniformity of the proposed linguistic inference, distinct from the independent prohibition. In the first citation the Hebrew gives Exodus 21:29 and English 21:36.
-/
namespace Talmud.PitTextAnalogy
open Catalog

def consistent (critic : Person) (same oxPossible pitPossible : Prop) :=
  critic=«abaye» ∧ (same → (oxPossible ↔ pitPossible)) ∧ pitPossible

theorem cost (s o p : Prop) (h : consistent «abaye» s o p) (k : ¬o) :
    ¬s ∧ p := by
  unfold consistent at h; grind

theorem independence (o : Prop) :
    (∃ s p, consistent «abaye» s o p) ∧ ((∃ p, consistent «abaye» True o p) ↔ o) := by
  constructor
  · exact ⟨False,True,by simp [consistent]⟩
  · constructor
    · rintro ⟨p,h⟩; exact (h.2.1 trivial).mpr h.2.2
    · intro h; exact ⟨True,by simp [consistent,h]⟩

end Talmud.PitTextAnalogy
