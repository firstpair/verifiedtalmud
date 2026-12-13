import VerifiedTalmud.Catalog

namespace Talmud.SiloamOrigin
open Catalog

/- SOURCE: Jerusalem Talmud Chagigah 1:1:18.
MODELING: Compare Samuel’s Siloam origin to an edge origin along one outward ray, assuming ordered locations and equal distance allowance. -/

def inner (p : Person) (center : Nat) (target : Nat) (reach : Nat) := p=«shmuel-(amora)» ∧ target≤center+reach

def outer (edge : Nat) (target : Nat) (reach : Nat) := target≤edge+reach

theorem extraRange (center : Nat) (edge : Nat) (target : Nat) (reach : Nat) : center≤edge → outer edge target reach → ¬inner «shmuel-(amora)» center target reach → 0<target-(center+reach) ∧ target-(center+reach)≤edge-center := by
  unfold inner outer at *
  grind

theorem distinguishingEndpoint (center : Nat) (edge : Nat) (reach : Nat) : ¬inner «shmuel-(amora)» center (edge+reach) reach ↔ center<edge := by
  unfold inner at *
  grind

end Talmud.SiloamOrigin
