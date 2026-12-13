import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Peah 4:3:1. Rabban Gamliel sets a floor and Akiva a ceiling. The continuation questions reductions.
MODEL: Necessary numerical constraints only, without assuming permission to offer fewer collections.
-/
namespace Talmud.CollectionWindows
open Catalog

def fits (v : Person) (n : Nat) :=
  (v=«rabban-gamliel» → 3≤n) ∧ (v=«rabbi-akiva» → n≤3)

theorem common (n : Nat) :
    fits «rabban-gamliel» n ∧ fits «rabbi-akiva» n ↔ n=3 := by
  simp [fits, «rabban-gamliel», «rabbi-akiva»]; omega

theorem added (n k : Nat) (h : fits «rabban-gamliel» n) (p : 0<k) :
    fits «rabban-gamliel» (n+k) ∧ ¬fits «rabbi-akiva» (n+k) := by
  simp [fits, «rabban-gamliel», «rabbi-akiva»] at *; omega

end Talmud.CollectionWindows
