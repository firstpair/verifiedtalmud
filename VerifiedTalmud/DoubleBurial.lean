import VerifiedTalmud.Catalog

namespace Talmud.DoubleBurial
open Catalog
set_option autoImplicit false

def burial (b : Prop) (x : Nat) := ((b → x=1) ∧ (¬b → x=2))

theorem count (b : Prop) (x : Nat) (h : burial b x) : x>0 ∧ (x<2 ↔ b) := by
  unfold burial at *
  by_cases z : b <;> simp_all <;> omega

theorem difference (x : Nat) (h : burial True x) : x≠0 ∧ ¬burial False x ∧ burial False (x+1) := by
  unfold burial at *
  grind

end Talmud.DoubleBurial
