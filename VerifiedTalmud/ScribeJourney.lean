import VerifiedTalmud.Catalog

namespace Talmud.ScribeJourney
open Catalog
set_option autoImplicit false

/- Locations are abstract labels. Model only the stated destination
   condition for the two scribes, without identifying the place. -/
def episode (sender scribe : Person) (origin destination appointed : Nat) :=
  sender = «king-solomon» ∧ scribe = «elihoref» ∧
  origin ≠ appointed ∧ destination = appointed

theorem relocation (o d a : Nat) (h : episode «king-solomon» «elihoref» o d a) :
    o ≠ d ∧ ∀ x, episode «king-solomon» «elihoref» o x a → x = d := by
  obtain ⟨_,_,hne,rfl⟩ := h
  exact ⟨hne,fun _ k => k.2.2.2⟩

theorem cannot_tell (o d : Nat) (h : o ≠ d) :
    (∃ a, episode «king-solomon» «elihoref» o d a) ∧
    (∃ a, a ≠ o ∧ a ≠ d ∧ ¬episode «king-solomon» «elihoref» o d a) := by
  refine ⟨⟨d,rfl,rfl,h,rfl⟩,o+d+1,by omega,by omega,?_⟩
  intro e
  have := e.2.2.2
  omega

theorem common_destination (o d a b : Nat)
    (h : episode «king-solomon» «elihoref» o d a) :
    d = b ↔ a = b := by rw [h.2.2.2]

end Talmud.ScribeJourney
