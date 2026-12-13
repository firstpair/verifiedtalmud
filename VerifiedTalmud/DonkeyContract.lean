import VerifiedTalmud.Catalog

namespace Talmud.DonkeyContract
open Catalog
set_option autoImplicit false

def allowed (r : Prop) (b c : Nat) := (r ∧ b≤c)

theorem contract (b c : Nat) (x : allowed True b c) : allowed True b b ∧ b≤c ∧ ¬allowed False b c ∧ allowed True 0 c := by
  unfold allowed at *
  grind

theorem increase (b c k : Nat) (x : allowed True b c) : allowed True (b+k) c ↔ k≤c-b := by
  unfold allowed at *
  grind

end Talmud.DonkeyContract
