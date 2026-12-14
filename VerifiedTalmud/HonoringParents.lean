import VerifiedTalmud.Catalog

namespace Talmud.HonoringParents
open Catalog

/- SOURCE: Kiddushin 30b:21.
MODELING: Read the two as-if consequences as a joint promise for honoring both parents. No converse asserted. -/

def teaching (father : Prop) (mother : Prop) (dwelling : Prop) (honor : Prop) := father ∧ mother → dwelling ∧ honor

theorem absenceOfCredit (father : Prop) (mother : Prop) (dwelling : Prop) (honor : Prop) : teaching father mother dwelling honor → (¬dwelling ∨ ¬honor) → father → ¬mother := by
  unfold teaching at *
  grind

theorem asymmetryOfEvidence  : ∀ a b : Prop, teaching a b True True := by
  unfold teaching at *
  grind

end Talmud.HonoringParents
