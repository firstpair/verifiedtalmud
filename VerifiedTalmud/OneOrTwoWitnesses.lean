import VerifiedTalmud.Catalog

namespace Talmud.OneOrTwoWitnesses
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 10:5:3.
MODELING: Formalize the two objections under the assumption of either one witness or two. Conflict records disagreement with the rule reported in Rav's name. -/

def single (one : Prop) (singlePermit : Prop) := one → singlePermit

def pair (p : Person) (one : Prop) (ravConflict : Prop) := p=rav ∧ (¬one → ravConflict)

theorem forcedAlternative (one : Prop) (singlePermit : Prop) (ravConflict : Prop) : single one singlePermit → pair rav one ravConflict → singlePermit ∨ ravConflict := by
  unfold single pair at *
  grind

theorem uniqueNonconflictingReading (one : Prop) (singlePermit : Prop) (ravConflict : Prop) : single one singlePermit → pair rav one ravConflict → ¬ravConflict → one ∧ singlePermit := by
  unfold single pair at *
  grind

end Talmud.OneOrTwoWitnesses
