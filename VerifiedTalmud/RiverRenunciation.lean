import VerifiedTalmud.Catalog

namespace Talmud.RiverRenunciation
open Catalog

/- SOURCE: Jerusalem Talmud Bava Kamma 10:5:2.
MODELING: On the specific river loss, test compatibility with a proposed presumption of despair. Silence is left open under Reish Lakish. -/

def riverRenunciation (p : Person) (cries : Prop) (despair : Prop) :=
 (p=«rabbi-shimon-b-lakish» ∧ (cries → ¬despair)) ∨ (p=«rabbi-yochanan-b-napacha» ∧ (despair))

theorem contrast (cries : Prop) (despair : Prop) : riverRenunciation «rabbi-shimon-b-lakish» cries despair ∧ riverRenunciation «rabbi-yochanan-b-napacha» cries despair ↔ ¬cries ∧ despair := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold riverRenunciation; grind

theorem intersection (cries : Prop) (despair : Prop) : riverRenunciation «rabbi-yochanan-b-napacha» cries despair ∧ ¬riverRenunciation «rabbi-shimon-b-lakish» cries despair ↔ cries ∧ despair := by
  have ne : «rabbi-shimon-b-lakish» ≠ «rabbi-yochanan-b-napacha» := by decide
  unfold riverRenunciation; grind

end Talmud.RiverRenunciation
