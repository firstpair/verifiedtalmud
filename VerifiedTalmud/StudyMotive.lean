import VerifiedTalmud.Catalog

namespace Talmud.StudyMotive
open Catalog
set_option autoImplicit false

/-! SOURCE distinguish the recipient's two attributes from
the stated motive. MODEL candidates who share one attribute. -/
def facts (priest learns : Person → Prop) :=
  priest «rabbi-acha-b-ulla» ∧ learns «rabbi-acha-b-ulla»
def reason (giver : Person) (priestBasis studyBasis : Prop) :=
  giver = «rabbi-yonah» ∧ ¬priestBasis ∧ studyBasis

theorem recipient_alone (p s : Person → Prop) (h : facts p s) :
    (p «rabbi-acha-b-ulla» ↔ s «rabbi-acha-b-ulla») ∧
    ¬reason «rabbi-yonah» (p «rabbi-acha-b-ulla») (s «rabbi-acha-b-ulla») := by
  simp [reason,h.1,h.2]

theorem distinct_predictions (other : Person) (h : other ≠ «rabbi-acha-b-ulla») :
    ∃ p s : Person → Prop, facts p s ∧ p other ∧ ¬s other := by
  exact ⟨fun _ => True,fun x => x = «rabbi-acha-b-ulla»,⟨trivial,rfl⟩,trivial,h⟩

theorem motive_adds_information (p s : Person → Prop) (h : facts p s) :
    ∃ a b, reason «rabbi-yonah» a b ∧ (a ↔ ¬p «rabbi-acha-b-ulla») ∧
      (b ↔ s «rabbi-acha-b-ulla») := by
  exact ⟨False,True,by simp [reason,h.1,h.2]⟩

end Talmud.StudyMotive
