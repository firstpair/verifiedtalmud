import VerifiedTalmud.Catalog

namespace Talmud.SkeinAssignment
open Catalog

/- SOURCE: Bekhorot 22a:7–8.
MODELING: Use the assignments in the clarified report of Johanan and the separate earth case. Compare hypothetical equal sizes across contexts. Ordering assumptions are explicit. -/

def human (p : Person) (size : Nat) (warp : Nat) := p=«rabbi-yochanan-b-napacha» ∧ warp≤size

def animal (p : Person) (size : Nat) (weft : Nat) := p=«rabbi-yochanan-b-napacha» ∧ weft≤size

def earth (size : Nat) (sack : Nat) := sack≤size

theorem isolatingWarp (size : Nat) (warp : Nat) (weft : Nat) (sack : Nat) : weft≤sack → (human «rabbi-yochanan-b-napacha» size warp ∧ ¬animal «rabbi-yochanan-b-napacha» size weft ∧ ¬earth size sack ↔ warp≤size ∧ size<weft) := by
  unfold human animal earth at *
  grind

theorem reverseInference (size : Nat) (warp : Nat) (weft : Nat) (sack : Nat) : earth size sack → ¬human «rabbi-yochanan-b-napacha» size warp → ¬animal «rabbi-yochanan-b-napacha» size weft → sack<warp ∧ sack<weft := by
  unfold human animal earth at *
  grind

end Talmud.SkeinAssignment
