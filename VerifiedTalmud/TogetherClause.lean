import VerifiedTalmud.Catalog

namespace Talmud.TogetherClause
open Catalog

/- SOURCE: Chullin 78b:4–6.
MODELING: Yonatan treats the two terms as covering either or both unless Scripture specifies together. Use the unqualified name as cited. -/

def togetherClause (p : Person) (a : Prop) (b : Prop) (together : Prop) := p=«rabbi-yonatan» ∧ ((a ∨ b) ∧ (together → a ∧ b))

theorem criterion (a : Prop) (b : Prop) : togetherClause «rabbi-yonatan» a b False ∧ ¬togetherClause «rabbi-yonatan» a b True ↔ ¬(a ↔ b) := by
  unfold togetherClause at *
  grind

theorem consequence (a : Prop) (b : Prop) (together : Prop) : togetherClause «rabbi-yonatan» a b together ↔ togetherClause «rabbi-yonatan» b a together := by
  unfold togetherClause at *
  grind

end Talmud.TogetherClause
