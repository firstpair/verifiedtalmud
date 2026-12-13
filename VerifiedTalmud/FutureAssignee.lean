import VerifiedTalmud.Catalog

/-!
SOURCE: Gittin 13b:7-11. Rav Ashi tests Ameimar’s explanation of Rav’s three-party loan assignment with a recipient born after the loan.
MODEL: Assume presence at assignment. Compare temporal eligibility alone under Rav’s unrestricted report and the original-obligation theory under Ashi’s objection.
-/
namespace Talmud.FutureAssignee
open Catalog

def possible (v : Person) (birth loan transfer : Nat) :=
  loan≤transfer ∧ birth≤transfer ∧ (v=«rav» ∨ birth≤loan)

theorem split (b l t : Nat) :
    (possible «rav» b l t ∧ ¬possible «amemar» b l t) ↔ l<b ∧ b≤t := by
  simp [possible,«rav»,«amemar»]; omega

theorem delay (l t : Nat) :
    (∃ b, possible «rav» b l t ∧ ¬possible «amemar» b l t) ↔ l<t := by
  constructor
  · rintro ⟨b,h⟩; rw [split] at h; omega
  · intro h; exact ⟨t,(split _ _ _).mpr ⟨h,Nat.le_refl _⟩⟩

end Talmud.FutureAssignee
