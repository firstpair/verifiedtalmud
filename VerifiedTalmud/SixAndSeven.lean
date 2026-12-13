import VerifiedTalmud.Catalog

namespace Talmud.SixAndSeven
open Catalog
set_option autoImplicit false

def six (x : Person) :=
  x = «abraham» ∨ x = «isaac» ∨ x = «jacob» ∨ x = «moses» ∨ x = «aaron» ∨ x = «miriam»
def preserved (davidIncluded : Prop) (x : Person) :=
  six x ∨ x = «benjamin» ∨ (davidIncluded ∧ x = «king-david»)
def four (x : Person) :=
  x = «benjamin» ∨ x = «amram» ∨ x = «jesse» ∨ x = «kilav»

theorem overlap (v : Prop) (x : Person) :
    preserved v x ∧ four x ↔ x = «benjamin» := by
  constructor
  · rintro ⟨p,h⟩
    rcases h with rfl | rfl | rfl | rfl
    · rfl
    all_goals
      revert p
      by_cases h : v
      · simp only [h]; unfold preserved six; decide
      · simp only [h]; unfold preserved six; decide
  · rintro rfl
    exact ⟨.inr (.inl rfl),.inl rfl⟩

theorem extra_name (x : Person) :
    preserved True x ∧ ¬preserved False x ↔ x = «king-david» := by
  constructor
  · unfold preserved
    grind
  · rintro rfl
    unfold preserved six
    decide

theorem no_shared (x : Person) (h : six x) : ¬four x := by
  intro f
  have e := (overlap False x).mp ⟨.inl h,f⟩
  subst x
  exact (by unfold six; decide : ¬six «benjamin») h

end Talmud.SixAndSeven
