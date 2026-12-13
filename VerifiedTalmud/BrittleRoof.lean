import VerifiedTalmud.Catalog

namespace Talmud.BrittleRoof
open Catalog

/- SOURCE: Sukkah 13b:5.
MODELING: Treat the named vegetables as air for the roof only. Use the supplied three-handbreadth interpretation for one continuous span, assuming the actual gap and vegetable strip are adjacent. -/

def fails (p : Person) (air greens : Nat) :=
 p=«shmuel-(amora)» ∧ 3≤air+greens

theorem combined (a b : Nat) (h : a<3) (j : b<3) : fails «shmuel-(amora)» a b ↔ (a=1 ∧ b=2) ∨ (a=2 ∧ b=1) ∨ (a=2 ∧ b=2) := by
  unfold fails at *
  grind

theorem dry (a b k : Nat) : fails «shmuel-(amora)» a (b+k) ↔ fails «shmuel-(amora)» (a+k) b := by
  unfold fails at *
  grind

end Talmud.BrittleRoof
