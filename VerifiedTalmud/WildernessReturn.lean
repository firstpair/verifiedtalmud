import VerifiedTalmud.Catalog

namespace Talmud.WildernessReturn
open Catalog
set_option autoImplicit false

def future (p : Person) (d k : Prop) := p=«rabbi-akiva» ∧ ¬d ∧ ¬k ∨ p=«rabbi-eliezer-b-hyrcanus» ∧ d ∧ k

theorem linked (d k : Prop) (x : future «rabbi-akiva» d k ∨ future «rabbi-eliezer-b-hyrcanus» d k) : (d ↔ k) ∧ (¬k ↔ future «rabbi-akiva» d k) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold future at *
  grind

theorem mixed (d k : Prop) : (¬future «rabbi-akiva» d k ∧ ¬future «rabbi-eliezer-b-hyrcanus» d k) ↔ (d ↔ ¬k) := by
  have distinct : «rabbi-akiva» ≠ «rabbi-eliezer-b-hyrcanus» := by decide
  unfold future at *
  grind

end Talmud.WildernessReturn
