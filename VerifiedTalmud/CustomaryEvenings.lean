import VerifiedTalmud.Catalog

namespace Talmud.CustomaryEvenings
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 8:7:1.
MODELING: Encode only the enumerated cases. Model the customary evening as an exclusive cutoff. A later end is a hypothetical comparator. -/

inductive Item where | wine | meat | garlic
open Item

def applies (p : Person) (i : Item) :=
  (p = «rabbi-yehudah-b-ilai» ∧ i ≠ garlic) ∨
  (p = «rabbi-yose-b-yehudah» ∧ i = garlic)

theorem coverage (i : Item) :
    applies «rabbi-yehudah-b-ilai» i ↔ ¬ applies «rabbi-yose-b-yehudah» i := by
  have h : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-yehudah» := by decide
  simp [applies,h,Ne.symm h]

def released (p : Person) (i : Item) (t eve : Nat) := applies p i ∧ eve ≤ t

theorem earlier (t eve stop : Nat) (i : Item) :
    ((released «rabbi-yehudah-b-ilai» i t eve ∨
      released «rabbi-yose-b-yehudah» i t eve) ∧ t < stop) ↔ eve ≤ t ∧ t < stop := by
  unfold released
  have := coverage i
  grind

theorem recover (x y : Nat) :
    (∀ t, released «rabbi-yose-b-yehudah» garlic t x ↔
      released «rabbi-yose-b-yehudah» garlic t y) ↔ x = y := by
  simp [released,applies]
  constructor
  · intro h
    have := h x
    have := h y
    omega
  · grind

end Talmud.CustomaryEvenings
