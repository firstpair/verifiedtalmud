import VerifiedTalmud.Catalog

namespace Talmud.IndeterminateSubstitute
open Catalog

/- SOURCE: Temurah 27b:14–16.
MODELING: Compare Rav's objection based on Meir's aversion to ineffective declarations with the unnamed reference case. Treat the stated specified and present referent as effective. -/

def mishnah (specified : Prop) (held : Prop) (effective : Prop) := (¬specified → ¬effective) ∧ (specified ∧ held → effective)

def presumption (p : Person) (effective : Prop) := p=«rabbi-meir» ∧ effective

theorem necessarySpecification (specified : Prop) (held : Prop) (effective : Prop) : mishnah specified held effective → presumption «rabbi-meir» effective → specified := by
  unfold mishnah presumption at *
  grind

theorem ownershipAloneInsufficient (specified : Prop) (held : Prop) (effective : Prop) : mishnah specified held effective → held → (presumption «rabbi-meir» effective ↔ specified) := by
  unfold mishnah presumption at *
  grind

end Talmud.IndeterminateSubstitute
