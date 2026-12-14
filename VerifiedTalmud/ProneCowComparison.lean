import VerifiedTalmud.Catalog

namespace Talmud.ProneCowComparison
open Catalog
set_option autoImplicit false

def caseLaw (p : Person) (w l : Prop) := p=«rabbi-shimon-b-lakish» ∧ (l ↔ ¬w) ∨ p=«rava» ∧ w ∧ l

theorem objection (l : Prop) : caseLaw «rava» True l ↔ ¬caseLaw «rabbi-shimon-b-lakish» True l := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rava» := by decide
  unfold caseLaw at *
  grind

theorem scope (w l : Prop) (x : caseLaw «rava» w l ∨ caseLaw «rabbi-shimon-b-lakish» w l) : (¬l → w) ∧ (l ∧ w → caseLaw «rava» w l) := by
  have distinct : «rabbi-shimon-b-lakish» ≠ «rava» := by decide
  unfold caseLaw at *
  grind

end Talmud.ProneCowComparison
