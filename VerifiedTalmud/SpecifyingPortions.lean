import VerifiedTalmud.Catalog

namespace Talmud.SpecifyingPortions
open Catalog

/- SOURCE: Jerusalem Talmud Beitzah 4:7:3.
MODELING: Contrast Eliezer’s declaration for the nonliving case with the additional marking demanded by the Sages. Treat the House of Shammai’s prior movement condition for living things separately. -/

def declared (p : Person) (said : Prop) (living : Prop) := p=Person.eliezer ∧ ¬living ∧ said

def specified (said : Prop) (marked : Prop) (living : Prop) := ¬living ∧ said ∧ marked

def animal (moved : Prop) (living : Prop) := living → moved

theorem whenMarkingMatters (said : Prop) (marked : Prop) (living : Prop) : declared Person.eliezer said living ∧ ¬specified said marked living ↔ said ∧ ¬living ∧ ¬marked := by
  unfold declared specified at *
  grind

theorem apparentInconsistency (said : Prop) (marked : Prop) (living : Prop) : declared Person.eliezer said living → animal False living ∧ (¬marked → ¬specified said marked living) := by
  unfold declared specified animal at *
  grind

end Talmud.SpecifyingPortions
