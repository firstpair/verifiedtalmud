import VerifiedTalmud.Catalog

namespace Talmud.ShardForm
open Catalog
set_option autoImplicit false

/- Candidate explanations for the negative ruling. -/
def compatible (speaker : Person) (needsPurityLaw needsVolume needsForm : Prop) :=
  speaker = «rabbi-shimon-b-lakish» ∧
  (needsPurityLaw ∨ needsVolume ∨ needsForm) ∧
  (needsPurityLaw → False) ∧ (needsVolume → False)

theorem elimination (a b c : Prop) :
    compatible «rabbi-shimon-b-lakish» a b c ↔ ¬a ∧ ¬b ∧ c := by
  unfold compatible
  grind

theorem multiple_failures (v f : Prop) :
    (∃ p : Prop, compatible «rabbi-shimon-b-lakish» p v f) ↔ ¬v ∧ f := by
  simp only [elimination]
  constructor
  · exact fun ⟨_,h⟩ => h.2
  · exact fun h => ⟨False,id,h⟩

end Talmud.ShardForm
