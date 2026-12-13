import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Kamma 62a:11. Rav Ashi answers Rav Yeimar about a claimed silver goblet in a burned building.
MODEL: Recovery through this route requires an oath and either personal means or being trusted with deposits. No inference about the preceding unresolved pearl.
-/
namespace Talmud.GobletEvidence
open Catalog

def recovery (v : Person) (means trusted oath : Prop) :=
  v=«rav-ashi» ∧ (means ∨ trusted) ∧ oath

theorem route (m t o : Prop) :
    recovery «rav-ashi» m t o ∧ ¬recovery «rav-ashi» m False o ↔ ¬m ∧ t ∧ o := by
  simp [recovery]; grind

theorem information (m t : Prop) :
    (∀ o, (recovery «rav-ashi» m t o ↔ o)) ↔ m ∨ t := by
  constructor
  · intro h; exact ((h True).mpr trivial).2.1
  · intro h o; simp [recovery,h]

end Talmud.GobletEvidence
