import VerifiedTalmud.Catalog

/-!
SOURCE: Pesachim 113a:6-7. Rav to his son on receiving payment before delivery, continuing :6.
MODEL: Model the advice as strict precedence of completion times, excluding simultaneous exchange for this test.
-/
namespace Talmud.CollectionOrder
open Catalog

def ordered (v : Person) (pay give : Nat) := v=«rav» ∧ pay<give

theorem margin (p g d : Nat) :
    ordered «rav» (p+d) g ↔ d<g-p := by
  simp [ordered]; omega

theorem uniform (p g m : Nat) :
    (∀ d, d≤m → ordered «rav» (p+d) g) ↔ p+m<g := by
  simp [ordered]; exact ⟨fun h => h m (by omega), fun _ _ _ => by omega⟩

end Talmud.CollectionOrder
