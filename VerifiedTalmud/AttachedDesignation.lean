import VerifiedTalmud.Catalog

namespace Talmud.AttachedDesignation
open Catalog

/- SOURCE: Menachot 70a:9–10.
MODELING: Use Abbahu’s first alternative conditionally. Assume effective designation if untithed status persists. The sages exclude attached teruma. -/

def first (p : Person) (persists : Prop) (sacred : Prop) := p=«rabbi-abahu» ∧ (persists → sacred)

def bar (attached : Prop) (sacred : Prop) := attached → ¬sacred

theorem lapseInference (persists : Prop) (attached : Prop) (sacred : Prop) : first «rabbi-abahu» persists sacred → bar attached sacred → attached → ¬persists := by
  unfold first bar at *
  grind

theorem survivalCost (persists : Prop) (attached : Prop) (sacred : Prop) : first «rabbi-abahu» persists sacred → persists → (bar attached sacred ↔ ¬attached) := by
  unfold first bar at *
  grind

end Talmud.AttachedDesignation
