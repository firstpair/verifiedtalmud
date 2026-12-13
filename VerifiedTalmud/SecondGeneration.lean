import VerifiedTalmud.Catalog

namespace Talmud.SecondGeneration
open Catalog
set_option autoImplicit false

/- For the two reported readings only, use true for the second
   generation and true for the sages rather than Eliezer. -/
def admitted (reader : Person) (second sages : Prop) :=
  (¬second ∧ sages) ∨ (second ∧ reader = «rabbah-b-nachmani»)

theorem reading_test (g s : Prop) :
    ¬(admitted «rabbah-b-nachmani» g s ↔ admitted «rabbi-yehoshua-b-levi» g s) ↔ g := by
  have h : «rabbi-yehoshua-b-levi» ≠ «rabbah-b-nachmani» := by decide
  unfold admitted
  grind

theorem authority_test (p : Person) (g : Prop) :
    (admitted p g True ↔ admitted p g False) ↔ g := by
  unfold admitted
  grind

theorem shared_dispute :
    ∀ s : Prop, admitted «rabbah-b-nachmani» False s ↔
      admitted «rabbi-yehoshua-b-levi» False s := by simp [admitted]

end Talmud.SecondGeneration
