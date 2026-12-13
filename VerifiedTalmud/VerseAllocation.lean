import VerifiedTalmud.Catalog

/-!
SOURCE: Sotah 29a:3. Akiva has four textual grounds, Ishmael three and a further inference. See 29a:2–7 on the proposed reason for allocating one text to terumah.
MODEL: Hold the first two conclusions fixed. Compare the remaining two, allowing an inference from terumah to priesthood but no converse.
-/
namespace Talmud.VerseAllocation
open Catalog

def derives (v : Person) (forTerumah bridge : Prop) :=
  v = «rabbi-akiva» ∨ (v = «rabbi-yishmael-b-elisha» ∧ forTerumah ∧ bridge)

theorem complete (t b : Prop) :
    (derives «rabbi-akiva» t b ↔ derives «rabbi-yishmael-b-elisha» t b) ↔ t ∧ b := by
  simp [derives, «rabbi-akiva», «rabbi-yishmael-b-elisha»]

theorem allocation (t : Prop) :
    (∃ b, derives «rabbi-yishmael-b-elisha» t b) ↔ t := by
  constructor
  · rintro ⟨b,h⟩
    simp [derives, «rabbi-akiva», «rabbi-yishmael-b-elisha»] at h
    exact h.1
  · exact fun h => ⟨True,Or.inr ⟨rfl,h,trivial⟩⟩

theorem independent (t : Prop) :
    derives «rabbi-akiva» t True ∧ derives «rabbi-akiva» t False := by
  simp [derives]

end Talmud.VerseAllocation
