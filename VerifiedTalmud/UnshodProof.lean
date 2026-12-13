import VerifiedTalmud.Catalog

namespace Talmud.UnshodProof
open Catalog

/- SOURCE: Yoma 77a:11.
MODELING: The proof about affliction from David's ascent is challenged by the alternative reading about normal mounts. Treat the two readings as possible explanations, not observed facts about David’s shoes. -/

def unshodProof (p : Person) (barefoot : Prop) (unmounted : Prop) := p=«king-david» ∧ (barefoot ∨ unmounted)

theorem criterion (barefoot : Prop) (unmounted : Prop) : unshodProof «king-david» barefoot unmounted ∧ ¬barefoot ↔ unmounted ∧ ¬barefoot := by
  unfold unshodProof at *
  grind

theorem consequence (barefoot : Prop) : unshodProof «king-david» barefoot False ↔ barefoot := by
  unfold unshodProof at *
  grind

end Talmud.UnshodProof
