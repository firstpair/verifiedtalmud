import VerifiedTalmud.Catalog

namespace Talmud.CandelabrumFlowers
open Catalog

/- SOURCE: Menachot 29a:1–2.
MODELING: Contrast the six branch and two central elements common to both calculations with the extra base flower and three additional knobs. -/

def count (central : Nat) (branch : Nat) (additional : Nat) (flowers : Nat) (knobs : Nat) := central=2 ∧ branch=6 ∧ flowers=central+branch+additional ∧ knobs=central+branch+3

theorem missingFlower (central : Nat) (branch : Nat) (additional : Nat) (flowers : Nat) (knobs : Nat) : count central branch additional flowers knobs → (flowers=9 ↔ additional=1) := by
  unfold count at *
  grind

theorem independentCheck (central : Nat) (branch : Nat) (additional : Nat) (flowers : Nat) (knobs : Nat) : count central branch additional flowers knobs → additional=1 → knobs=11 ∧ knobs=flowers+2 := by
  unfold count at *
  grind

end Talmud.CandelabrumFlowers
