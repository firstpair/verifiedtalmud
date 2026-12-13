import VerifiedTalmud.Catalog

namespace Talmud.FlameDiscernment
open Catalog

/- SOURCE: Berakhot 53b:9–10.
MODELING: Rava’s actual benefit criterion and two proposed discrimination tests, without assuming either comparison easier. -/

def demand (p : Person) (benefit : Prop) := p=rava ∧ benefit

def coin (p : Person) (coins : Prop) := p=«ulla» ∧ coins

def proxy (benefit : Prop) (coins : Prop) := coins ↔ benefit

theorem coinInference (benefit : Prop) (coins : Prop) : coin «ulla» coins → proxy benefit coins → demand rava benefit := by
  unfold demand coin proxy at *
  grind

theorem independentTests (benefit : Prop) (coins : Prop) (weights : Prop) : coin «ulla» coins → proxy benefit coins → ¬weights → ¬(weights ↔ benefit) := by
  unfold coin proxy at *
  grind

end Talmud.FlameDiscernment
