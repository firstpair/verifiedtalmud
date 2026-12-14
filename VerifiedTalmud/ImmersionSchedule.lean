import VerifiedTalmud.Catalog

namespace Talmud.ImmersionSchedule
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 2:2:1–2.
MODELING: Consider Sabbath immersion immediately before the festival. Model the small-vessel exception separately from the House of Hillel's permission for people. -/

def exception (person : Prop) (small : Prop) (incidental : Prop) := ¬person ∧ small ∧ incidental

def combined (person : Prop) (small : Prop) (incidental : Prop) := person ∨ (small ∧ incidental)

theorem beyondTheException (person : Prop) (small : Prop) (incidental : Prop) : combined person small incidental ∧ ¬exception person small incidental ↔ person := by
  unfold exception combined at *
  grind

theorem relevanceOfSize (person : Prop) (incidental : Prop) : ¬(combined person True incidental ↔ combined person False incidental) ↔ ¬person ∧ incidental := by
  unfold combined at *
  grind

end Talmud.ImmersionSchedule
