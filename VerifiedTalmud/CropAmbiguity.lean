import VerifiedTalmud.Catalog

namespace Talmud.CropAmbiguity
open Catalog

/- SOURCE: Moed Katan 6a:11–13.
MODELING: The text leaves the assignment of the early-crop and grain explanations open. Model both allocations with a switch. Hold earlier blossom recognition absent. -/

def earlyVisit (p : Person) (elazarSeason early grain : Prop) :=
 (p=«rabbi-elazar-b-pedat» ∧ ((elazarSeason ∧ early) ∨ (¬elazarSeason ∧ grain))) ∨
 (p=«rabbi-yose-b-chanina» ∧ ((elazarSeason ∧ grain) ∨ (¬elazarSeason ∧ early)))

theorem joint (s e g : Prop) : earlyVisit «rabbi-elazar-b-pedat» s e g ∧ earlyVisit «rabbi-yose-b-chanina» s e g ↔ e ∧ g := by
  have h : «rabbi-elazar-b-pedat» ≠ «rabbi-yose-b-chanina» := by decide
  unfold earlyVisit; grind

theorem diagnostic (e g : Prop) : ¬(earlyVisit «rabbi-elazar-b-pedat» True e g ↔ earlyVisit «rabbi-elazar-b-pedat» False e g) ↔ (e ∧ ¬g) ∨ (g ∧ ¬e) := by
  have h : «rabbi-elazar-b-pedat» ≠ «rabbi-yose-b-chanina» := by decide
  unfold earlyVisit; grind

end Talmud.CropAmbiguity
