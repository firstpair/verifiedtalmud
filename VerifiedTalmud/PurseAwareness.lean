import VerifiedTalmud.Catalog

namespace Talmud.PurseAwareness
open Catalog
set_option autoImplicit false

def noticed (p : Person) (l f c : Nat) := p=«rabbi-yitzhak» ∧ l<c ∧ c≤f

theorem bracket (l f c : Nat) (x : noticed «rabbi-yitzhak» l f c) : l<f ∧ f-l=(c-l)+(f-c) := by
  unfold noticed at *
  grind

theorem delay (l f c k : Nat) (x : noticed «rabbi-yitzhak» l f c) : noticed «rabbi-yitzhak» l f (c+k) ↔ k≤f-c := by
  unfold noticed at *
  grind

end Talmud.PurseAwareness
