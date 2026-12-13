import VerifiedTalmud.Catalog

namespace Talmud.JubileeConditions
open Catalog
set_option autoImplicit false

def inForce (p : Person) (land sound freedom : Prop) :=
  (p = «rabbi-yehudah-b-ilai» ∧ freedom) ∨ (p = «rabbi-yose-b-chalafta» ∧ sound) ∨ (p = «rabbi-yochanan-b-napacha» ∧ land ∧ sound ∧ freedom)

theorem missing (l s f : Prop) :
    inForce «rabbi-yehudah-b-ilai» l s f ∧ inForce «rabbi-yose-b-chalafta» l s f ∧ ¬inForce «rabbi-yochanan-b-napacha» l s f ↔ ¬l ∧ s ∧ f := by
  unfold inForce
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-yochanan-b-napacha» := by decide
  have b : «rabbi-yose-b-chalafta» ≠ «rabbi-yochanan-b-napacha» := by decide
  have c : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  grind

theorem consensus (l s f : Prop) :
    (inForce «rabbi-yehudah-b-ilai» l s f ↔ inForce «rabbi-yochanan-b-napacha» l s f) ∧
      (inForce «rabbi-yose-b-chalafta» l s f ↔ inForce «rabbi-yochanan-b-napacha» l s f) ↔ (l ∧ s ∧ f) ∨ (¬s ∧ ¬f) := by
  unfold inForce
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-yochanan-b-napacha» := by decide
  have b : «rabbi-yose-b-chalafta» ≠ «rabbi-yochanan-b-napacha» := by decide
  have c : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  grind

end Talmud.JubileeConditions
