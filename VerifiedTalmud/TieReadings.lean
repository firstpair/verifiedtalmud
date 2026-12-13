import VerifiedTalmud.Catalog

namespace Talmud.TieReadings
open Catalog
set_option autoImplicit false

def explicitCases (p : Person) (outcome : Nat → Nat → Prop) := p=«rabbi-chiyya» ∧ outcome 1 2 ∧ ¬outcome 2 1

theorem opposed (f : Nat → Nat → Prop) (x : explicitCases «rabbi-chiyya» f) : ¬((f 1 2 → ¬f 1 1) ∧ (¬f 2 1 → f 1 1)) := by
  unfold explicitCases at *
  grind

theorem undecided : ∃ f g : Nat → Nat → Prop, explicitCases «rabbi-chiyya» f ∧ explicitCases «rabbi-chiyya» g ∧ f 1 1 ∧ ¬g 1 1 := by
  exact ⟨(fun a b => a≤b),(fun a b => a<b),⟨rfl,by decide,by decide⟩,⟨rfl,by decide,by decide⟩,by decide,by decide⟩

end Talmud.TieReadings
