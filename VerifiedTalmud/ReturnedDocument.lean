import VerifiedTalmud.Catalog

namespace Talmud.ReturnedDocument
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 1:1:8.
MODELING: Jeremiah’s two return cases, both written domestically. Attempt denotes a failed overseas delivery. Compare the declaration test against treating the trip itself as decisive. -/

def declare (p : Person) (foreignSign : Prop) (attempt : Prop) (home : Prop) := p=«rabbi-yirmeyah» ∧ attempt ∧ home ∧ foreignSign

def journey (attempt : Prop) (home : Prop) := attempt ∧ home

theorem superfluousDeclaration (foreignSign : Prop) (attempt : Prop) (home : Prop) : journey attempt home ∧ ¬declare «rabbi-yirmeyah» foreignSign attempt home ↔ attempt ∧ home ∧ ¬foreignSign := by
  unfold declare journey at *
  grind

theorem controlSigning (foreignSign : Prop) (attempt : Prop) (home : Prop) : journey attempt home → (declare «rabbi-yirmeyah» foreignSign attempt home ↔ ¬declare «rabbi-yirmeyah» (¬foreignSign) attempt home) := by
  unfold declare journey at *
  grind

end Talmud.ReturnedDocument
