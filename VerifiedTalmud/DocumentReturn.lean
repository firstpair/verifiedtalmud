import VerifiedTalmud.Catalog

namespace Talmud.DocumentReturn
open Catalog

/- SOURCE: Ketubot 51b:1–2.
MODELING: Meir and the sages attach the return decision to different collection rules. Consider only the two classes described. -/

def meir (p : Person) (guarantee : Prop) (collect : Prop) (restore : Prop) := p=«rabbi-meir» ∧ (collect ↔ guarantee) ∧ (restore ↔ ¬collect)

def others (collect : Prop) (restore : Prop) := collect ∧ ¬restore

theorem agreement (guarantee : Prop) (collect : Prop) (restore : Prop) : meir «rabbi-meir» guarantee collect restore ∧ others collect restore ↔ guarantee ∧ collect ∧ ¬restore := by
  unfold meir others at *
  grind

theorem diagnosticRelease (guarantee : Prop) (collect : Prop) (restore : Prop) : meir «rabbi-meir» guarantee collect restore → (restore ↔ ¬guarantee ∧ ¬collect) := by
  unfold meir at *
  grind

end Talmud.DocumentReturn
