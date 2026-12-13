import VerifiedTalmud.Catalog

namespace Talmud.WitnessPigments
open Catalog
set_option autoImplicit false

def pigments (p : Person) (a b : Prop) := p=«rabbi-shimon-b-lakish» ∧ ((a ∧ ¬b) ∨ (¬a ∧ b))

theorem recover (a b c : Prop) (h : pigments «rabbi-shimon-b-lakish» a b) (j : pigments «rabbi-shimon-b-lakish» a c) : (b ↔ c) ∧ ¬pigments «rabbi-shimon-b-lakish» b c := by
  unfold pigments at *
  grind

theorem reverse (a b : Prop) (x : pigments «rabbi-shimon-b-lakish» a b) : pigments «rabbi-shimon-b-lakish» b a ∧ pigments «rabbi-shimon-b-lakish» (¬a) (¬b) ∧ ¬pigments «rabbi-shimon-b-lakish» (¬a) b := by
  unfold pigments at *
  grind

end Talmud.WitnessPigments
