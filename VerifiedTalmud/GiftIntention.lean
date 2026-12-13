import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Sheviit 10:4:6. Yohanan allows a change of mind, defending a sincere original yes. Rav describes his own practice.
MODEL: Compare sincere promises against the stronger personal standard of keeping the instruction.
-/
namespace Talmud.GiftIntention
open Catalog

def meets (v : Person) (sincere kept : Prop) :=
  sincere ∧ (v=«rabbi-yochanan-b-napacha» ∨ kept)

theorem exception (s k : Prop) :
    (meets «rabbi-yochanan-b-napacha» s k ∧ ¬meets «rav» s k) ↔ s ∧ ¬k := by
  simp [meets,«rabbi-yochanan-b-napacha»,«rav»]; grind

theorem practice (s k : Nat → Prop) :
    (∀ i, meets «rav» (s i) (k i)) ↔
     (∀ i, meets «rabbi-yochanan-b-napacha» (s i) (k i)) ∧ ∀ i, k i := by
  simp [meets,«rabbi-yochanan-b-napacha»,«rav»]; grind

end Talmud.GiftIntention
