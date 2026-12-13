import VerifiedTalmud.Catalog

namespace Talmud.FourthYearPractice
open Catalog

/- SOURCE: Jerusalem Talmud Peah 7:5:11.
MODELING: Model Joshua ben Levi's public-practice method conditional on a relevant community, reflecting Mana’s objection. Compare Abin’s alternative analogy to second tithe. -/

def custom (p : Person) (unsettled : Prop) (relevant : Prop) (publicTithes : Prop) (tithe : Prop) := p=«rabbi-yehoshua-b-levi» ∧ (unsettled ∧ relevant → (tithe ↔ publicTithes))

def analogy (secondTithes : Prop) (tithe : Prop) := tithe ↔ secondTithes

theorem conflictingVerdicts (unsettled : Prop) (relevant : Prop) (publicTithes : Prop) (secondTithes : Prop) (tithe : Prop) : unsettled → relevant → ¬(publicTithes ↔ secondTithes) → custom «rabbi-yehoshua-b-levi» unsettled relevant publicTithes tithe → ¬analogy secondTithes tithe := by
  unfold custom analogy at *
  grind

theorem independentResolution (unsettled : Prop) (relevant : Prop) (publicTithes : Prop) (secondTithes : Prop) (tithe : Prop) : ¬relevant → ¬secondTithes → analogy secondTithes tithe → ¬tithe ∧ custom «rabbi-yehoshua-b-levi» unsettled relevant publicTithes True := by
  unfold custom analogy at *
  grind

end Talmud.FourthYearPractice
