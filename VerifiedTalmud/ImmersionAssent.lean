import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Chagigah 3:1:2. Johanan first likens Abba Shaul and Simeon, then allows only one direction of agreement.
MODEL: represent the basket test and the loose-grip test as independently endorsable restrictions. Follow the Hebrew subject שמעון.
-/
namespace Talmud.ImmersionAssent
open Catalog

def asymmetry (v : Person) (basket grip : Person → Prop) :=
  v = «rabbi-yochanan-b-napacha» ∧ basket «abba-shaul» ∧ grip «shimon-bar-yochai» ∧
    basket «shimon-bar-yochai» ∧ ¬grip «abba-shaul»

theorem sharedButDistinct (b g : Person → Prop)
    (h : asymmetry «rabbi-yochanan-b-napacha» b g) :
    (∃ p, b p ∧ g p) ∧ ¬(∀ p, b p ↔ g p) := by
  unfold asymmetry at h
  exact ⟨⟨«shimon-bar-yochai»,h.2.2.2.1,h.2.2.1⟩,fun e =>
    h.2.2.2.2 ((e «abba-shaul»).mp h.2.1)⟩

theorem onlyOneDirection (b g : Person → Prop)
    (h : asymmetry «rabbi-yochanan-b-napacha» b g)
    (p : Person) (pair : p = «abba-shaul» ∨ p = «shimon-bar-yochai») :
    (g p → b p) ∧ ((b p → g p) ↔ p = «shimon-bar-yochai») := by
  unfold asymmetry at h
  grind

end Talmud.ImmersionAssent
