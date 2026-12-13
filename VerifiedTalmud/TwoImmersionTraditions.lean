import VerifiedTalmud.Catalog

namespace Talmud.TwoImmersionTraditions
open Catalog

/- SOURCE: Berakhot 22a:18.
MODELING: Yannai reports both traditions and praises personal stringency. Neither tradition is read as a recommendation binding everyone. -/

def report (p : Person) (strict : Prop) (lenient : Prop) (chooses : Prop) (reward : Prop) := p=«rabbi-yannai» ∧ strict ∧ lenient ∧ (chooses → reward)

theorem noUniversalObligationFollows (strict : Prop) (lenient : Prop) (chooses : Prop) (reward : Prop) : report «rabbi-yannai» strict lenient chooses reward → report «rabbi-yannai» strict lenient False reward := by
  unfold report at *
  grind

theorem directionOfThePromise (strict : Prop) (lenient : Prop) (reward : Prop) : strict → lenient → (report «rabbi-yannai» strict lenient True reward ↔ reward) ∧ report «rabbi-yannai» strict lenient False reward := by
  unfold report at *
  grind

end Talmud.TwoImmersionTraditions
