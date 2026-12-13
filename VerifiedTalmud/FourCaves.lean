import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 101a:2-4. Shimon places four chambers around a courtyard, with a four-four-three-one-one distribution in each.
MODEL: Count intended places only, assuming all chambers can be realized. No excavation or overlap claim.
-/
namespace Talmud.FourCaves
open Catalog

def capacity (v : Person) (courts : Nat) :=
  if v=«shimon-bar-yochai» then 4*courts*(4+4+3+1+1) else 0

theorem minimum (c n : Nat) :
    n≤capacity «shimon-bar-yochai» c ↔ (n+51)/52≤c := by
  simp [capacity]; omega

theorem loss (c n : Nat) (h : 0<c) (k : n≤capacity «shimon-bar-yochai» c) :
    capacity «shimon-bar-yochai» c-13<n ↔ capacity «shimon-bar-yochai» c-n<13 := by
  simp [capacity] at *; omega

end Talmud.FourCaves
