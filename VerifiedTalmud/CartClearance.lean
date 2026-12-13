import VerifiedTalmud.Catalog

namespace Talmud.CartClearance
open Catalog

/- SOURCE: Jerusalem Talmud Bava Batra 3:11:1.
MODELING: Represent the loaded-cart test by a single stipulated capacity bound, using additive load units for cart and stones. This models Eliezer’s condition only. -/

def permits (p : Option Person) (cap cart stones : Nat) :=
  p=some Person.eliezer ∧ cart+stones≤cap

theorem load (c t s : Nat) (h : t≤c) : permits (some Person.eliezer) c t s ↔ s≤c-t := by
  simp [permits] <;> omega

theorem range (c t n : Nat) : (∀ s, s≤n → permits (some Person.eliezer) c t s) ↔ permits (some Person.eliezer) c t n := by
  constructor
  · intro h; exact h n (by omega)
  · simp [permits]; omega

end Talmud.CartClearance
