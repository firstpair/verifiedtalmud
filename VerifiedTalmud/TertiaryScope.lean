import VerifiedTalmud.Catalog

namespace Talmud.TertiaryScope
open Catalog

/- SOURCE: Jerusalem Talmud Sotah 5:2:1–2.
MODELING: Model the two initially unassigned readings of Akiva’s scope, then add the text’s inference that Rav takes the broader side. The parameter records which reading belongs to Rav. Leave the later exceptions for specific contacts outside this model. -/

def applies (p : Person) (broad heave : Prop) :=
  heave ∨ (p = rav ∧ broad) ∨ (p = «shmuel-(amora)» ∧ ¬broad)

theorem invariant (b h : Prop) :
    (applies rav b h ↔ applies «shmuel-(amora)» b h) ↔ h := by
  have k : rav ≠ «shmuel-(amora)» := by decide
  unfold applies
  grind

theorem assignment (b : Prop) (test : applies rav b False) :
    b ∧ ¬applies «shmuel-(amora)» b False := by
  have k : rav ≠ «shmuel-(amora)» := by decide
  unfold applies at *
  grind

theorem diagnostic (h : Prop) :
    (∀ a b : Prop, (applies rav a h ↔ applies rav b h) → (a ↔ b)) ↔ ¬h := by
  constructor
  · intro k
    have := k True False
    unfold applies at this
    grind
  · have ne : rav ≠ «shmuel-(amora)» := by decide
    unfold applies
    grind

end Talmud.TertiaryScope
