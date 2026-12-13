import VerifiedTalmud.Catalog

namespace Talmud.RockAdjacency
open Catalog

/- SOURCE: Bava Batra 103b:2–3.
MODELING: Pappa leaves intervening soil unresolved. Compare a strict reading of adjacency and a hypothetical reading allowing intervening earth. Ignore independently excluded rocks. -/

def rockAdjacency (p : Person) (atEdge : Prop) (soil : Prop) (extended : Prop) := p=«rav-pappa» ∧ (atEdge ∧ (¬soil ∨ extended))

theorem criterion (atEdge : Prop) (soil : Prop) : rockAdjacency «rav-pappa» atEdge soil True ∧ ¬rockAdjacency «rav-pappa» atEdge soil False ↔ atEdge ∧ soil := by
  unfold rockAdjacency at *
  grind

theorem consequence (atEdge : Prop) (soil : Prop) : rockAdjacency «rav-pappa» atEdge soil True ∧ rockAdjacency «rav-pappa» atEdge soil False ↔ atEdge ∧ ¬soil := by
  unfold rockAdjacency at *
  grind

end Talmud.RockAdjacency
