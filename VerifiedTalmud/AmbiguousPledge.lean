import VerifiedTalmud.Catalog

/-!
SOURCE: Ketubot 69a:3. Rav's ambiguous question seeks both rulings. Recovery after a sale implies recovery after a pledge. Compare the reverse test in 69a:4 and responses at 69a:1,5.
MODEL: initially allow any monotone pair of answers, not just the two reported rulings.
-/
namespace Talmud.AmbiguousPledge
open Catalog

def possible (v : Person) (sale pledge : Prop) := v = «rav» ∧ (sale → pledge)

theorem saleInformation (s : Prop) :
    (∀ p q, possible «rav» s p → possible «rav» s q → (p ↔ q)) ↔ s := by
  simp [possible]
  constructor
  · intro h
    have := h True False
    grind
  · grind

theorem pledgeInformation (p : Prop) :
    (∀ s t, possible «rav» s p → possible «rav» t p → (s ↔ t)) ↔ ¬p := by
  simp [possible]
  constructor
  · intro h
    have := h True False
    grind
  · grind

def recovery (v : Person) (dowry : Prop) := v = «rabi» ∧ dowry

theorem reports (d : Prop) :
    possible «rav» (recovery «rabi» d) (recovery «rabi» d) ∧
    possible «rav» (recovery «rabbi-yochanan-b-napacha» d) (recovery «rabbi-yochanan-b-napacha» d) ∧
    (¬(recovery «rabi» d ↔ recovery «rabbi-yochanan-b-napacha» d) ↔ d) := by
  simp [possible,recovery,«rabi»,«rabbi-yochanan-b-napacha»]

end Talmud.AmbiguousPledge
