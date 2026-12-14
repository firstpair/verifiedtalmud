import VerifiedTalmud.Catalog

namespace Talmud.DocumentSecurity
open Catalog

/- SOURCE: Jerusalem Talmud Sheviit 10:1:2.
MODELING: Yohanan treats a document lacking property security as remitted. Compare the question's pledge analogy for every document with a version confined to secured ones. -/

def caseRule (p : Person) (document : Prop) (security : Prop) (remitted : Prop) := p=«rabbi-yochanan-b-napacha» ∧ document ∧ ¬security ∧ remitted

def pledge (document : Prop) (remitted : Prop) := document → ¬remitted

def restricted (document : Prop) (security : Prop) (remitted : Prop) := document ∧ security → ¬remitted

theorem refiningTheAnalogy (document : Prop) (security : Prop) (remitted : Prop) : caseRule «rabbi-yochanan-b-napacha» document security remitted → ¬pledge document remitted ∧ restricted document security remitted := by
  unfold caseRule pledge restricted at *
  grind

theorem onlyPossibleCountercase (document : Prop) (security : Prop) (remitted : Prop) : restricted document security remitted → (¬pledge document remitted ↔ caseRule «rabbi-yochanan-b-napacha» document security remitted) := by
  unfold caseRule pledge restricted at *
  grind

end Talmud.DocumentSecurity
