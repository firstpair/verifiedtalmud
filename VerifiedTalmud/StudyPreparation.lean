import VerifiedTalmud.Catalog

namespace Talmud.StudyPreparation
open Catalog

/- SOURCE: Keritot 6a:3.
MODELING: Mesharshiya’s counsel on review before entry and visual attention while seated. Separate advice about flowing water omitted. -/

def routine (p : Person) (review : Nat) (entry : Nat) (watches : Prop) := p=«rav-mesharshiya» ∧ review<entry ∧ watches

theorem reviewDeadline (review : Nat) (entry : Nat) (delay : Nat) (watches : Prop) : routine «rav-mesharshiya» review entry watches → (routine «rav-mesharshiya» (review+delay) entry watches ↔ delay<entry-review) := by
  unfold routine at *
  grind

theorem noCompensation (review : Nat) (entry : Nat) (delay : Nat) (watches : Prop) : ¬watches → ¬routine «rav-mesharshiya» review (entry+delay) watches := by
  unfold routine at *
  grind

end Talmud.StudyPreparation
