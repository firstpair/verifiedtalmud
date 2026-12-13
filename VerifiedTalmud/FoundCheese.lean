import VerifiedTalmud.Catalog

namespace Talmud.FoundCheese
open Catalog
set_option autoImplicit false

def permitted (a b : Nat) (d : Prop) := (d ∧ b<a)

theorem combine (a b c e : Nat) (d : Prop) (x : permitted a b d) (y : permitted c e d) : permitted (a+c) (b+e) d := by
  unfold permitted at *
  grind

theorem deficit (a b : Nat) (d : Prop) (x : permitted a b d) : ¬permitted a (b+1) d ↔ a=b+1 := by
  unfold permitted at *
  grind

end Talmud.FoundCheese
