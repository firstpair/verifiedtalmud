import VerifiedTalmud.Catalog

namespace Talmud.TimnahRoutes
open Catalog
set_option autoImplicit false

/-! Model only literal ascent and descent, with discrete elevations.
Distinct places need not have distinct elevations. -/
def trips (start : Person → Nat) (up down : Nat) :=
  start «judah» < up ∧ down < start «samson»

theorem shared_site (start : Person → Nat) :
    (∃ site, trips start site site) ↔ start «judah» + 1 < start «samson» := by
  constructor
  · rintro ⟨x,h,k⟩
    omega
  · intro h
    exact ⟨start «judah» + 1, Nat.lt_succ_self _, h⟩

theorem unique_elevation (start : Person → Nat) :
    (∃ x, trips start x x ∧ ∀ y, trips start y y → y = x) ↔
    start «samson» = start «judah» + 2 := by
  unfold trips
  constructor
  · rintro ⟨x,⟨h,k⟩,e⟩
    have a := e (start «judah» + 1)
    have b := e (start «samson» - 1)
    omega
  · intro h
    refine ⟨start «judah» + 1, by omega, ?_⟩
    intros
    omega

theorem two_sites_only (start : Person → Nat) :
    ((∃ x y, trips start x y) ∧ ¬ ∃ z, trips start z z) ↔
    0 < start «samson» ∧ start «samson» ≤ start «judah» + 1 := by
  rw [shared_site]
  unfold trips
  constructor
  · rintro ⟨⟨x,y,h,k⟩,l⟩
    omega
  · intro h
    exact ⟨⟨start «judah» + 1,0,by omega⟩,by omega⟩

theorem opposite_directions (base gap : Nat) :
    ∃ start, start «judah» = base ∧ start «samson» = base + gap + 2 ∧
      trips start (base+1) (base+1) ∧ trips start (base+2) base := by
  refine ⟨fun p => if p = «judah» then base else base + gap + 2, ?_⟩
  simp [trips,show «samson» ≠ «judah» by decide]
  omega


end Talmud.TimnahRoutes
