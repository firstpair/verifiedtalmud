import VerifiedTalmud.Catalog

namespace Talmud.PruningCalendar
open Catalog
set_option autoImplicit false

/- Ordered time indices, using the same exclusive endpoint convention. -/
def byRule (p : Person) (weeks fifth t : Nat) :=
  (p = «shimon-bar-yochai» ∧ t < weeks) ∨
  (p = «rabbi-yehoshua-b-hananyah» ∧ t < fifth)

theorem three_positions (w n f : Nat) (a : w < n) (b : n < f) :
    (∃ t, t < n ∧ ¬byRule «shimon-bar-yochai» w f t) ∧
    (∃ t, byRule «rabbi-yehoshua-b-hananyah» w f t ∧ ¬ t < n) := by
  have h : «shimon-bar-yochai» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  exact ⟨⟨w,a,by simp [byRule,h]⟩,⟨n,.inr ⟨rfl,b⟩,by omega⟩⟩

theorem distinction (w f t : Nat) :
    (byRule «rabbi-yehoshua-b-hananyah» w f t ∧
    ¬byRule «shimon-bar-yochai» w f t) ↔ w ≤ t ∧ t < f := by
  have h : «shimon-bar-yochai» ≠ «rabbi-yehoshua-b-hananyah» := by decide
  simp [byRule,h,Ne.symm h,and_comm]

end Talmud.PruningCalendar
