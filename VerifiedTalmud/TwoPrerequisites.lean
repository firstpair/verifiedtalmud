import VerifiedTalmud.Catalog

namespace Talmud.TwoPrerequisites
open Catalog

/- SOURCE: Sanhedrin 98a:6–7.
MODELING: Treat Hama's statement and Zeiri's report of Hanina as necessary conditions only. No historical identification of the kingdom is required. -/

def hama (p : Person) (coming : Prop) (ruleEnded : Prop) := p=«rabbi-hama-b-r-hanina» ∧ (coming → ruleEnded)

def zeiriCase (p : Person) (coming : Prop) (prideEnded : Prop) := p=«zeiri» ∧ (coming → prideEnded)

theorem eitherImpediment (coming : Prop) (ruleEnded : Prop) (prideEnded : Prop) : hama «rabbi-hama-b-r-hanina» coming ruleEnded → zeiriCase «zeiri» coming prideEnded → (¬ruleEnded ∨ ¬prideEnded) → ¬coming := by
  unfold hama zeiriCase at *
  grind

theorem notAPrediction (ruleEnded : Prop) (prideEnded : Prop) : ruleEnded → prideEnded → ∀ outcome : Prop, hama «rabbi-hama-b-r-hanina» outcome ruleEnded ∧ zeiriCase «zeiri» outcome prideEnded := by
  unfold hama zeiriCase at *
  grind

end Talmud.TwoPrerequisites
