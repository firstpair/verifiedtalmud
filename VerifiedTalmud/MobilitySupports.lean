import VerifiedTalmud.Catalog

namespace Talmud.MobilitySupports
open Catalog

/- SOURCE: Shabbat 66a:3–5.
MODELING: Represent three exclusive support types. Track the impurity and Sabbath classifications without extending courtyard access to the third class. -/

def classes (simple : Prop) (chair : Prop) (other : Prop) (impure : Prop) (outside : Prop) := (simple ∧ ¬chair ∧ ¬other ∧ impure ∧ outside) ∨ (¬simple ∧ chair ∧ ¬other ∧ impure ∧ ¬outside) ∨ (¬simple ∧ ¬chair ∧ other ∧ ¬impure ∧ ¬outside)

theorem discriminatingChair (simple : Prop) (chair : Prop) (other : Prop) (impure : Prop) (outside : Prop) : classes simple chair other impure outside → (impure ∧ ¬outside ↔ chair) := by
  unfold classes at *
  grind

theorem asymmetricTests (simple : Prop) (chair : Prop) (other : Prop) (impure : Prop) (outside : Prop) : classes simple chair other impure outside → (outside → impure) ∧ ((impure → outside) ↔ ¬chair) := by
  unfold classes at *
  grind

end Talmud.MobilitySupports
