import VerifiedTalmud.Catalog

namespace Talmud.CaperComponents
open Catalog
set_option autoImplicit false

def tithes (p : Person) (f b c : Prop) := p=«rabbi-eliezer-b-hyrcanus» ∧ (f ∨ b ∨ c) ∨ p=«rabbi-akiva» ∧ b

theorem only (f b c : Prop) : tithes «rabbi-eliezer-b-hyrcanus» f b c ∧ ¬tithes «rabbi-akiva» f b c ↔ (f ∨ c) ∧ ¬b := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold tithes at *
  grind

theorem remove (f b c : Prop) (h : tithes «rabbi-akiva» f b c) : tithes «rabbi-eliezer-b-hyrcanus» f b c ∧ (tithes «rabbi-eliezer-b-hyrcanus» f False c ↔ f ∨ c) := by
  have distinct : «rabbi-eliezer-b-hyrcanus» ≠ «rabbi-akiva» := by decide
  unfold tithes at *
  grind

end Talmud.CaperComponents
