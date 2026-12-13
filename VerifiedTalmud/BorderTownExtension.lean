import VerifiedTalmud.Catalog

namespace Talmud.BorderTownExtension
open Catalog

/- SOURCE: Gittin 4a:6–7.
MODELING: Use Abaye's distinction to model successively added foreign routes, ordinary remote towns, adjacent towns and the enclosed village example. Compare the two additions without assigning precise mileage. -/

def first (p : Person) (remote : Prop) (near : Prop) := p=«rabban-gamliel» ∧ (remote ∨ near)

def second (p : Person) (remote : Prop) (near : Prop) (enclosed : Prop) := p=Person.eliezer ∧ (remote ∨ near ∨ enclosed)

theorem furtherRoute (remote : Prop) (near : Prop) (enclosed : Prop) : second Person.eliezer remote near enclosed ∧ ¬first «rabban-gamliel» remote near ↔ enclosed ∧ ¬remote ∧ ¬near := by
  unfold first second at *
  grind

theorem dependenceOnGeography (remote : Prop) (near : Prop) (enclosed : Prop) : (enclosed → near) → (second Person.eliezer remote near enclosed ↔ first «rabban-gamliel» remote near) := by
  unfold first second at *
  grind

end Talmud.BorderTownExtension
