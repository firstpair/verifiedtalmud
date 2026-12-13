import VerifiedTalmud.Catalog

namespace Talmud.DragonDoubt
open Catalog

/- SOURCE: Avodah Zarah 42a:19–20.
MODELING: A possibility set records which agents might have severed the image. Restrict to the two reported cases, both retaining the Jewish agent as possible. Distinguish the proposed analogy to spontaneous breakage from the decree. -/

def fits (p : Person) (otherPossible analogy decree ok : Prop) :=
  p = «rabbi-yose-b-yasyan» ∧
  (ok ↔ otherPossible) ∧ (analogy → ¬decree → ok)

theorem obstruction (p a d : Prop) :
    (∃ ok, fits «rabbi-yose-b-yasyan» p a d ok) ↔ (a → ¬p → d) := by
  constructor
  · rintro ⟨o,h⟩
    unfold fits at h
    grind
  · intro h
    exact ⟨p,by unfold fits; grind⟩

theorem needDecree (d : Prop) :
    (∀ p, ∃ ok, fits «rabbi-yose-b-yasyan» p True d ok) ↔ d := by
  simp only [obstruction]
  constructor
  · intro h
    exact h False trivial id
  · grind

end Talmud.DragonDoubt
