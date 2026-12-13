import VerifiedTalmud.Catalog

namespace Talmud.LotsEssential
open Catalog
set_option autoImplicit false

/- false = Rabbi Judah's framework, true = Rabbi Nehemiah's.
   false = first transmission, true = second. Only drawing the lot. -/
def essential (speaker : Person) (later neh : Bool) :=
  (speaker = «rabbi-yannai» ∧ (later = true ∨ neh = true)) ∨
  (speaker = «rabbi-yochanan-b-napacha» ∧ later = true ∧ neh = true)

theorem ordered (v n : Bool) :
    essential «rabbi-yochanan-b-napacha» v n → essential «rabbi-yannai» v n := by
  have diff : «rabbi-yannai» ≠ «rabbi-yochanan-b-napacha» := by decide
  simp [essential, diff,Ne.symm diff]
  grind

theorem dispute (v n : Bool) :
    essential «rabbi-yannai» v n ∧ ¬essential «rabbi-yochanan-b-napacha» v n ↔ v ≠ n := by
  unfold essential
  cases v <;> cases n <;> decide

theorem switching (n : Bool) :
    ((essential «rabbi-yannai» false n ↔ essential «rabbi-yannai» true n) ↔ n = true) ∧
    ((essential «rabbi-yochanan-b-napacha» false n ↔
      essential «rabbi-yochanan-b-napacha» true n) ↔ n = false) := by
  unfold essential
  cases n <;> decide

end Talmud.LotsEssential
