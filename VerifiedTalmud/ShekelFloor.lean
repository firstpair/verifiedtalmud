import VerifiedTalmud.Catalog

namespace Talmud.ShekelFloor
open Catalog
set_option autoImplicit false

def floorValue (p : Person) (s u : Nat) := p=«rabbi-yose-b-yehudah» ∧ (0<u ∧ u≤s)

theorem difference (s u : Nat) (h : 0<u) : (0<s ∧ ¬floorValue «rabbi-yose-b-yehudah» s u ↔ 0<s ∧ s<u) ∧ floorValue «rabbi-yose-b-yehudah» u u := by
  unfold floorValue at *
  grind

theorem discount (s u k : Nat) (x : floorValue «rabbi-yose-b-yehudah» s u) : (floorValue «rabbi-yose-b-yehudah» (s-k) u ↔ k≤s-u) ∧ (s=u → (0<k → ¬floorValue «rabbi-yose-b-yehudah» (s-k) u)) := by
  unfold floorValue at *
  grind

end Talmud.ShekelFloor
