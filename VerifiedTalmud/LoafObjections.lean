import VerifiedTalmud.Catalog

namespace Talmud.LoafObjections
open Catalog

/- SOURCE: Shevuot 21a:9–10.
MODELING: Model only the stated objections to liability, not all grounds for it. Certainty refers to the warning and action to the violation. -/

def omission (p : Person) (action : Prop) := p=«rabbi-yochanan-b-napacha» ∧ ¬action

def warning (p : Person) (certain : Prop) := p=«rabbi-shimon-b-lakish» ∧ ¬certain

theorem separatingFacts (action : Prop) (certain : Prop) : (omission «rabbi-yochanan-b-napacha» action ↔ warning «rabbi-shimon-b-lakish» certain) ↔ (action ↔ certain) := by
  unfold omission warning at *
  grind

theorem changingTheWarning (action : Prop) : ¬action → omission «rabbi-yochanan-b-napacha» action ∧ warning «rabbi-shimon-b-lakish» False ∧ ¬warning «rabbi-shimon-b-lakish» True := by
  unfold omission warning at *
  grind

end Talmud.LoafObjections
