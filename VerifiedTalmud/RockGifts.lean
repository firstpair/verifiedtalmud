import VerifiedTalmud.Catalog

namespace Talmud.RockGifts
open Catalog
set_option autoImplicit false

def allot (p : Person) (w o : Nat) := p=«rabbi-eliezer-b-hyrcanus» ∧ (w=100 ∧ o=100)

theorem total (w o : Nat) (x : allot «rabbi-eliezer-b-hyrcanus» w o) : w+o=200 ∧ w=o := by
  unfold allot at *
  grind

theorem shortage (w o : Nat) (x : allot «rabbi-eliezer-b-hyrcanus» w o) (a b : Nat) (d : a+b<200) : a<w ∨ b<o := by
  unfold allot at *
  grind

end Talmud.RockGifts
