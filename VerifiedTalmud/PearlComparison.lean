import VerifiedTalmud.Catalog

namespace Talmud.PearlComparison
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:16.
MODELING: Read Yannai's comparison as a contrast of small gain and greater loss in common ordered value units. Model Lakish's price contrast independently, without assigning probabilities. -/

def pearl (p : Person) (gain : Nat) (loss : Nat) := p=«rabbi-yannai» ∧ gain<loss

def price (p : Person) (gain : Nat) (values : Nat) := p=«rabbi-shimon-b-lakish» ∧ gain<values

theorem doubleMargin (gain : Nat) (loss : Nat) (values : Nat) : pearl «rabbi-yannai» gain loss → price «rabbi-shimon-b-lakish» gain values → gain+1≤loss ∧ gain+1≤values := by
  unfold pearl price at *
  grind

theorem whichComparisonBinds (gain : Nat) (loss : Nat) (values : Nat) : loss≤values → (pearl «rabbi-yannai» gain loss ↔ pearl «rabbi-yannai» gain loss ∧ price «rabbi-shimon-b-lakish» gain values) := by
  unfold pearl price at *
  grind

end Talmud.PearlComparison
