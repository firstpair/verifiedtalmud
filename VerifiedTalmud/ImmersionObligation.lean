import VerifiedTalmud.Catalog

namespace Talmud.ImmersionObligation
open Catalog

/- SOURCE: Yoma 30b:1–3.
MODELING: For the disputed preparatory immersion separate service validity from a positive command violation. Exclude the distinct missing morning sanctification. -/

def zoma (p : Person) (valid : Prop) (breach : Prop) := p=«shimon-b-zoma» ∧ valid ∧ breach

def yehuda (p : Person) (valid : Prop) (breach : Prop) := p=«rabbi-yehudah-b-ilai» ∧ valid ∧ ¬breach

theorem whatTheValidityTextProves (valid : Prop) (breach : Prop) : zoma «shimon-b-zoma» valid breach ∨ yehuda «rabbi-yehudah-b-ilai» valid breach ↔ valid := by
  unfold zoma yehuda at *
  grind

theorem practicalDivergence (valid : Prop) (breach : Prop) : valid → (breach ↔ zoma «shimon-b-zoma» valid breach ∧ ¬yehuda «rabbi-yehudah-b-ilai» valid breach) := by
  unfold zoma yehuda at *
  grind

end Talmud.ImmersionObligation
