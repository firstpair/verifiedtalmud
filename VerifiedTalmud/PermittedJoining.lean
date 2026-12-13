import VerifiedTalmud.Catalog
/-! 35b:12. Two amounts in common units, with some forbidden substance present. Model only the joining test. -/
namespace Talmud.PermittedJoining
open Catalog

def measure (p : Person) (nazir : Bool) (bad good : Nat) :=
  if p = «rabbi-yochanan-b-napacha» ∧ nazir then bad + good else bad
theorem separates (b g k : Nat) :
    (measure «rabbi-yochanan-b-napacha» false b g < k ∧ k ≤ measure «rabbi-yochanan-b-napacha» true b g) ↔ b < k ∧ k-b ≤ g := by
  simp [measure]; omega
theorem minimum (b k : Nat) (_h : 0 < b) (u : b < k) :
    measure «rabbi-yochanan-b-napacha» true b (k-b) = k ∧ ∀ g < k-b, measure «rabbi-yochanan-b-napacha» true b g < k := by
  simp [measure]; constructor
  · omega
  · intro g hg; omega

end Talmud.PermittedJoining
