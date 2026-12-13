import VerifiedTalmud.Catalog

namespace Talmud.NailMethods
open Catalog

/- SOURCE: Shabbat 94b:5–6.
MODELING: Within the hand and utensil comparison, consider liability as distinct from the rabbinic prohibition. The rejected reading would extend exemption for the Sages to both. -/

def eliezer (p : Person) (liable : Prop) := p=Person.eliezer ∧ liable

def sages (tool : Prop) (liable : Prop) := liable ↔ tool

def rejected (liable : Prop) := ¬liable

theorem disputeLocalized (tool : Prop) (liable : Prop) : eliezer Person.eliezer liable → (sages tool liable ↔ tool) := by
  unfold eliezer sages at *
  grind

theorem whichEvidenceDecides (tool : Prop) (liable : Prop) : ¬(sages tool liable ↔ rejected liable) ↔ tool := by
  unfold sages rejected at *
  grind

end Talmud.NailMethods
