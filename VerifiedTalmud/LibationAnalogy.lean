import VerifiedTalmud.Catalog

namespace Talmud.LibationAnalogy
open Catalog
set_option autoImplicit false

def transfer (p : Person) (measure season : Bool) (logs : Nat) (feast : Bool) :=
  p = «rabbi-shimon-b-lakish» ∧ (measure = false ∨ 3 ≤ logs) ∧
    (season = true ∨ feast = true)

theorem quantity_probe (m s : Bool) :
    transfer «rabbi-shimon-b-lakish» m s 1 true ↔ m = false := by
  simp [transfer]

theorem date_probe (m s : Bool) :
    transfer «rabbi-shimon-b-lakish» m s 3 false ↔ s = true := by
  simp [transfer]

theorem readings_compatible (m s : Bool) :
    (∀ n : Nat, 0 < n → ∀ f : Bool, transfer «rabbi-shimon-b-lakish» m s n f ↔ f = true)
    ↔ m = false ∧ s = false := by
  constructor
  · intro h
    exact ⟨(quantity_probe m s).mp ((h 1 (by decide) true).mpr rfl), by
      cases hs : s
      · rfl
      · exact Bool.noConfusion ((h 3 (by decide) false).mp ((date_probe m s).mpr hs))⟩
  · rintro ⟨rfl,rfl⟩
    simp [transfer]

end Talmud.LibationAnalogy
