import VerifiedTalmud.Catalog

namespace Talmud.SecondActObjection
open Catalog

/- SOURCE: Yevamot 95a:14–15.
MODELING: After an initial maamar, Gamliel removes a second declaration as a ground. Model the objection that a document or release still suffices. Restrict to these three candidate grounds. -/

def restricted (p : Person) (document : Prop) (release : Prop) (bar : Prop) := p=«rabban-gamliel» ∧ (bar ↔ document ∨ release)

def broader (secondDeclaration : Prop) (document : Prop) (release : Prop) (bar : Prop) := bar ↔ secondDeclaration ∨ document ∨ release

theorem removingTheSecondDeclaration (document : Prop) (release : Prop) (bar : Prop) : restricted «rabban-gamliel» document release bar → bar → ¬document → release := by
  unfold restricted at *
  grind

theorem exactChange (secondDeclaration : Prop) (document : Prop) (release : Prop) (bar : Prop) : ¬(restricted «rabban-gamliel» document release bar ↔ broader secondDeclaration document release bar) ↔ secondDeclaration ∧ ¬document ∧ ¬release := by
  unfold restricted broader at *
  grind

end Talmud.SecondActObjection
