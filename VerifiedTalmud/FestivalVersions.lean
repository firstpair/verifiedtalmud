import VerifiedTalmud.Catalog

namespace Talmud.FestivalVersions
open Catalog
set_option autoImplicit false

/- true stands for exclusion from the community. Compare the two
   accounts of action and counterproposal without choosing a recension. -/
def accounts (subject judge objector : Person) (action proposal : Prop) :=
  subject = «rav-natan-b-asiya» ∧ judge = «rav-yosef-b-chiyya» ∧ objector = «abaye» ∧
    ((action ∧ ¬proposal) ∨ (¬action ∧ proposal))

theorem opposite (a b : Prop) (h : accounts «rav-natan-b-asiya» «rav-yosef-b-chiyya» «abaye» a b) :
    a ↔ ¬b := by unfold accounts at h; grind

theorem identifies (a b x y : Prop)
    (h : accounts «rav-natan-b-asiya» «rav-yosef-b-chiyya» «abaye» a b)
    (k : accounts «rav-natan-b-asiya» «rav-yosef-b-chiyya» «abaye» x y) :
    (a ↔ x) ↔ (b ↔ y) := by
  rw [opposite a b h,opposite x y k]
  grind

theorem not_fixed (a : Prop) :
    ∃ b, accounts «rav-natan-b-asiya» «rav-yosef-b-chiyya» «abaye» a b := by
  exact ⟨¬a,by unfold accounts; grind⟩

end Talmud.FestivalVersions
