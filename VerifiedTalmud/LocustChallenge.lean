import VerifiedTalmud.Catalog

namespace Talmud.LocustChallenge
open Catalog

/- SOURCE: Jerusalem Talmud Berakhot 6:1:20.
MODELING: Test Rabbi Haggai's initial formula against the Mishnah on locusts. The conflict presumes one exclusive formula, not a rule for the final blessing. -/

def extension (p : Person) (living : Prop) (kinds : Prop) := p=«rabbi-haggai» ∧ (living → kinds)

def mishna (mishnaCase : Prop) (general : Prop) := mishnaCase → general

theorem conflictOnLocusts (living : Prop) (mishnaCase : Prop) (kinds : Prop) (general : Prop) : extension «rabbi-haggai» living kinds → mishna mishnaCase general → living → mishnaCase → kinds ∧ general := by
  unfold extension mishna at *
  grind

theorem scopeOfException (living : Prop) (mishnaCase : Prop) (kinds : Prop) (general : Prop) : mishna mishnaCase general → mishnaCase → ¬(kinds ∧ general) → (extension «rabbi-haggai» living kinds ↔ ¬living) := by
  unfold extension mishna at *
  grind

end Talmud.LocustChallenge
