import VerifiedTalmud.Catalog

namespace Talmud.PersistentPair
open Catalog
set_option autoImplicit false

/- Under the repeated-identity reading, no literal death precedes
   a later appearance. The figurative reading allows poverty instead. -/
def consistent (reader named : Person) (reported later died : Nat) (poor : Prop) :=
  reader = «rabbi-shimon-b-lakish» ∧ named = «aviram1» ∧
  later < died ∧ (died ≤ reported ∨ poor)

theorem later_appearance (r l d : Nat) (h : r < l) (p : Prop) :
    consistent «rabbi-shimon-b-lakish» «aviram1» r l d p ↔ l<d ∧ p := by
  simp [consistent]
  grind

theorem alternative (r l : Nat) (h : r < l) :
    (∃ d, consistent «rabbi-shimon-b-lakish» «aviram1» r l d True) ∧
      ¬∃ d, consistent «rabbi-shimon-b-lakish» «aviram1» r l d False := by
  constructor
  · exact ⟨l+1,(later_appearance r l _ h _).mpr ⟨by omega,trivial⟩⟩
  · rintro ⟨d,w⟩
    exact ((later_appearance r l d h _).mp w).2

end Talmud.PersistentPair
