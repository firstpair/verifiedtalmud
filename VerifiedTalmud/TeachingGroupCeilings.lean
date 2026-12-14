import VerifiedTalmud.Catalog

namespace Talmud.TeachingGroupCeilings
open Catalog
set_option autoImplicit false

def limits (n : Nat) (a c : Prop) := ((a ↔ n<3) ∧ (c ↔ n<2))

theorem gap (n : Nat) (a c : Prop) (h : limits n a c) : (a ∧ ¬c ↔ n=2) ∧ (c → a) := by
  unfold limits at *
  grind

theorem addition (n : Nat) (a c b d : Prop) (h : limits n a c) (k : limits (n+1) b d) : (b ↔ c) ∧ (d → a) := by
  unfold limits at *
  grind

end Talmud.TeachingGroupCeilings
