import VerifiedTalmud.Catalog

namespace Talmud.CrownBurden
open Catalog
set_option autoImplicit false

def burden (p : Person) (w s l : Nat) := p=«rabbi-yose-b-chanina» ∧ (s+l=w)

theorem reduce (w s l m : Nat) (x : burden «rabbi-yose-b-chanina» w s l) (h : m≤w) : (l≤m ↔ w-m≤s) ∧ (s≤w) := by
  unfold burden at *
  grind

theorem alternatives (w s l : Nat) (x : burden «rabbi-yose-b-chanina» w s l) : (l=0 ↔ w=s) ∧ (l=w ↔ s=0) := by
  unfold burden at *
  grind

end Talmud.CrownBurden
