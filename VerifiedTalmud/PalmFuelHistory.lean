import VerifiedTalmud.Catalog

namespace Talmud.PalmFuelHistory
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 3:1:6.
MODELING: Assi’s two dry fuel categories distinguished by whether the palm material was previously moist. The short title Rabbi Assi uses the index’s second Asi key without an independent biographical identification. -/

def wood (p : Person) (dry : Prop) (wasWet : Prop) := p=«rabbi-assi» ∧ dry ∧ wasWet

def straw (dry : Prop) (wasWet : Prop) := dry ∧ ¬wasWet

theorem exhaustion (dry : Prop) (wasWet : Prop) : dry ↔ (wood «rabbi-assi» dry wasWet ∨ straw dry wasWet) ∧ ¬(wood «rabbi-assi» dry wasWet ∧ straw dry wasWet) := by
  unfold wood straw at *
  grind

theorem historyMatters (dry : Prop) (wasWet : Prop) : dry → (wood «rabbi-assi» dry wasWet ↔ ¬straw dry wasWet) := by
  unfold wood straw at *
  grind

end Talmud.PalmFuelHistory
