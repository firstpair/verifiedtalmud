import VerifiedTalmud.Catalog

namespace Talmud.SekhanyaQuestion
open Catalog

/- SOURCE: Avodah Zarah 17a:1–2.
MODELING: Model Jacob’s reported distinction as an argument, without endorsing the ruling. Assume the restricted offering use is disallowed and a matching lowly destination is allowed by his analogy. -/

def coherent (speaker : Person) (offering matching allowed : Prop) :=
  speaker = «yaakov-of-the-village-of-sekhanya» ∧
  (offering → ¬allowed) ∧ (matching → allowed)

theorem consistent (o m : Prop) :
    (∃ a, coherent «yaakov-of-the-village-of-sekhanya» o m a) ↔ ¬(o ∧ m) := by
  constructor
  · rintro ⟨a,h⟩
    unfold coherent at h
    grind
  · intro h
    exact ⟨m,by unfold coherent; grind⟩

theorem scope (o m : Prop) :
    (coherent «yaakov-of-the-village-of-sekhanya» o m True ∧
    coherent «yaakov-of-the-village-of-sekhanya» o m False) ↔ ¬o ∧ ¬m := by
  simp [coherent]

end Talmud.SekhanyaQuestion
