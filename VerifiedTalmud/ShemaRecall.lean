import VerifiedTalmud.Catalog

namespace Talmud.ShemaRecall
open Catalog

/- SOURCE: Berakhot 16a:4–5.
MODELING: Restrict to uncertainty between the repeated writing clauses. Apply Yohanan’s habitual continuation qualification only at the named continuation. -/

def restart (p : Person) (doubt continued : Prop) := p=«rabbi-yochanan-b-napacha» ∧ doubt ∧ ¬continued

theorem gap (d c : Prop) : d ∧ ¬restart «rabbi-yochanan-b-napacha» d c ↔ d ∧ c := by
  unfold restart at *
  grind

theorem both (d a b : Prop) : restart «rabbi-yochanan-b-napacha» d a ∧ restart «rabbi-yochanan-b-napacha» d b ↔ d ∧ ¬(a ∨ b) := by
  unfold restart at *
  grind

end Talmud.ShemaRecall
