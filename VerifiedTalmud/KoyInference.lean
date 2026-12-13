import VerifiedTalmud.Catalog

namespace Talmud.KoyInference
open Catalog
set_option autoImplicit false

/- For observers, a ruling to cover may be based on certainty,
   or on weekday stringency in a case of doubt. -/
def compatible (speaker : Person) (festival certain : Prop) :=
  speaker = «the-babylonian-rebbi-immi» ∧ (certain ∨ ¬festival)

theorem revealing (f : Prop) :
    (∀ certain, compatible «the-babylonian-rebbi-immi» f certain → certain) ↔ f := by
  constructor
  · intro all
    by_cases h : f
    · exact h
    · exact (all False ⟨rfl,.inr h⟩).elim
  · rintro h c ⟨_,k|k⟩
    · exact k
    · exact (k h).elim

theorem weekday :
    compatible «the-babylonian-rebbi-immi» False True ∧ compatible «the-babylonian-rebbi-immi» False False ∧
    ¬compatible «the-babylonian-rebbi-immi» True False := by
  simp [compatible]

end Talmud.KoyInference
