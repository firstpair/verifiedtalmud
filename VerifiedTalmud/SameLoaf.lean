import VerifiedTalmud.Catalog

namespace Talmud.SameLoaf
open Catalog
set_option autoImplicit false

def repeatLoaf (a b c : Nat) := (a=b ∧ b=c)

theorem middle (a b c : Nat) (x : repeatLoaf a b c) : a=c ∧ ¬repeatLoaf a (b+1) c := by
  unfold repeatLoaf at *
  grind

theorem unique (a b c d : Nat) (x : repeatLoaf a b c) (y : repeatLoaf a d c) : b=d ∧ repeatLoaf c d a := by
  unfold repeatLoaf at *
  grind

end Talmud.SameLoaf
