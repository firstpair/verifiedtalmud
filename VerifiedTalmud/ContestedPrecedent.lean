import VerifiedTalmud.Catalog

namespace Talmud.ContestedPrecedent
open Catalog

/- SOURCE: Bava Batra 130b:13.
MODELING: Consider only a challenged ruling. Rava requires prior consultation if available and rules out both discarding and following after his death. Do not infer approval from silence. -/

def guide (p : Person) (living : Prop) (consulted : Prop) (discard : Prop) (follow : Prop) := p=rava ∧ (living → discard → consulted) ∧ (¬living → ¬discard ∧ ¬follow)

theorem prerequisites (living : Prop) (consulted : Prop) (discard : Prop) (follow : Prop) : guide rava living consulted discard follow → discard → living ∧ consulted := by
  unfold guide at *
  grind

theorem preservationIsNotEndorsement (living : Prop) (consulted : Prop) (discard : Prop) (follow : Prop) : guide rava living consulted discard follow → ¬living → ¬(¬discard → follow) := by
  unfold guide at *
  grind

end Talmud.ContestedPrecedent
