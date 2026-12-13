import VerifiedTalmud.Catalog

namespace Talmud.LiftedMeasure
open Catalog
set_option autoImplicit false

/- Hypothetical tracking of each original unit after mixing. The claim
   of identity is represented separately from withdrawing equal volume. -/
def selected (p : Person) (fallen lifted : Nat) :=
  p = «rabbi-eliezer-b-hyrcanus» ∧ fallen = lifted

theorem isolation (a b total : Nat) (h : a < total) :
    selected «rabbi-eliezer-b-hyrcanus» a b ↔
      ∀ i, i < total → i ≠ b → i ≠ a := by
  unfold selected
  constructor
  · rintro ⟨_,rfl⟩ i _ h
    exact h
  · intro hh
    exact ⟨rfl,by grind⟩

theorem equal_count_insufficient (a total : Nat) (ha : a < total) (ht : 2 ≤ total) :
    ∃ b c, b < total ∧ c < total ∧ selected «rabbi-eliezer-b-hyrcanus» a b ∧
      ¬selected «rabbi-eliezer-b-hyrcanus» a c := by
  by_cases zero : a = 0
  · exact ⟨a,1,ha,by omega,⟨rfl,rfl⟩,by simp [selected,zero]⟩
  · exact ⟨a,0,ha,by omega,⟨rfl,rfl⟩,by simp [selected,zero]⟩

theorem unique (a b c : Nat) (h : selected «rabbi-eliezer-b-hyrcanus» a b)
    (g : selected «rabbi-eliezer-b-hyrcanus» a c) : b = c := h.2.symm.trans g.2

end Talmud.LiftedMeasure
