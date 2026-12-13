import VerifiedTalmud.Catalog

namespace Talmud.EggDiscovery
open Catalog
set_option autoImplicit false

/-! SOURCE 7a:16–20, continuing at 7b:1. MODELING no river or
other obstacle. An explanation must account for the empty inspection. -/
def prior (careful returned : Prop) := ¬careful ∨ returned
def heardTest (via : Person) (calls : Nat → Prop) := via = «rav-gamda» ∧ ∃ n, calls n
def possible (careful returned male : Prop) := prior careful returned ∨ ¬male

theorem return_required (calls : Nat → Prop) (h : heardTest «rav-gamda» calls)
    (returned : Prop) :
    possible True returned (∃ n, calls n) ↔ returned := by
  simp [possible,prior,h.2]

theorem no_early_explanation (careful returned male : Prop) :
    (possible careful returned male ∧ ¬prior careful returned) ↔
      careful ∧ ¬returned ∧ ¬male := by
  unfold possible prior
  grind

theorem no_fixed_radius (radius : Nat) :
    ∃ calls : Nat → Prop, heardTest «rav-gamda» calls ∧
      ∀ i, i ≤ radius → ¬calls i := by
  exact ⟨fun i => radius + 1 = i,⟨rfl,radius+1,by omega⟩,fun i h => by omega⟩

theorem bounded_survey (calls : Nat → Prop) (radius : Nat)
    (bound : ∀ i, calls i → i ≤ radius) :
    heardTest «rav-gamda» calls ↔ ∃ i, i ≤ radius ∧ calls i := by
  constructor
  · rintro ⟨_,i,h⟩
    exact ⟨i,bound i h,h⟩
  · rintro ⟨i,_,h⟩
    exact ⟨rfl,i,h⟩

end Talmud.EggDiscovery
