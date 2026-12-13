import VerifiedTalmud.Catalog

namespace Talmud.OdorException
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 10:5:4.
MODELING: Use Ila’s two reported concessions for Simeon as limits on the exemption in the small-quantity discussion. Do not assume that absence of either ground independently suffices. -/

def limits (p : Person) (odor : Prop) (prohibited : Prop) (exempt : Prop) := p=«shimon-bar-yochai» ∧ (odor → ¬exempt) ∧ (prohibited → ¬exempt)

def response (odor : Prop) := ¬odor

theorem residualBar (odor : Prop) (prohibited : Prop) (exempt : Prop) : response odor → exempt → (¬limits «shimon-bar-yochai» odor prohibited exempt ↔ prohibited) := by
  unfold limits response at *
  grind

theorem possibleExemption (odor : Prop) (prohibited : Prop) : limits «shimon-bar-yochai» odor prohibited True ↔ ¬odor ∧ ¬prohibited := by
  unfold limits at *
  grind

end Talmud.OdorException
