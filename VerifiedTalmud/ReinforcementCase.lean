import VerifiedTalmud.Catalog

namespace Talmud.ReinforcementCase
open Catalog

/- SOURCE: Yevamot 85b:1–4.
MODELING: Only on the attribution of the alternative to Rabbi Yehuda HaNasi, compare reinforcement of rabbinic prohibitions with making the instigator bear the penalty. Test retention of the marriage contract. -/

def retentionGap (p : Person) (rabbinic : Prop) (heEncourages : Prop) (retains : Prop) := p=rabi ∧ ((retains ↔ heEncourages) ∧ ¬(retains ↔ ¬rabbinic))

theorem criterion (rabbinic : Prop) (heEncourages : Prop) (retains : Prop) (r : rabbinic) (k : retains) : retentionGap rabi rabbinic heEncourages retains ↔ heEncourages := by
  unfold retentionGap at *
  grind

theorem consequence (rabbinic : Prop) (heEncourages : Prop) (retains : Prop) : retentionGap rabi rabbinic heEncourages retains ↔ (rabbinic ↔ heEncourages) ∧ (retains ↔ heEncourages) := by
  unfold retentionGap at *
  grind

end Talmud.ReinforcementCase
