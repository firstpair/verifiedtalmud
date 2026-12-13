import VerifiedTalmud.Catalog

namespace Talmud.HeavenGrouping
open Catalog
set_option autoImplicit false

/- Hypothesis under test only: seven distinct levels might be
   grouped into two nonempty units. The passage does not propose it. -/
def grouping (coarse fine : Person) (a b : Nat) :=
  coarse = «rabbi-yehudah-b-ilai» ∧ fine = «rabbi-shimon-b-lakish» ∧
  0 < a ∧ 0 < b ∧ a+b = 7

theorem no_uniform (a b : Nat) (h : grouping «rabbi-yehudah-b-ilai» «rabbi-shimon-b-lakish» a b) :
    a ≠ b ∧ (a ≥ 4 ∨ b ≥ 4) := by
  have := h.2.2
  omega

theorem small_class (a : Nat) :
    (∃ b, grouping «rabbi-yehudah-b-ilai» «rabbi-shimon-b-lakish» a b ∧ a ≤ b)
    ↔ 1 ≤ a ∧ a ≤ 3 := by
  constructor
  · rintro ⟨b,r,le⟩
    have := r.2.2
    omega
  · intro h
    exact ⟨7-a,⟨rfl,rfl,by omega⟩,by omega⟩

/- Rav's reported change of place answers the separate question
   about an inventory within the sevenfold account. -/
def relocated (authority petitioner : Person) (early late change : Nat) :=
  authority = «rav» ∧ petitioner = «king-david» ∧ early < change ∧ change ≤ late

theorem chronology (a b : Nat) :
    (∃ t, relocated «rav» «king-david» a b t) ↔ a < b := by
  constructor
  · rintro ⟨t,_,_,left,right⟩
    omega
  · intro h
    exact ⟨b,rfl,rfl,h,Nat.le_refl _⟩

theorem unique_transition (a b : Nat) (ha : a < b) :
    (∀ t u, relocated «rav» «king-david» a b t →
      relocated «rav» «king-david» a b u → t = u) ↔ b = a+1 := by
  constructor
  · intro h
    have := h (a+1) b ⟨rfl,rfl,by omega⟩ ⟨rfl,rfl,by omega⟩
    omega
  · rintro h t u ⟨_,_,x,y⟩ ⟨_,_,z,w⟩
    omega

end Talmud.HeavenGrouping
