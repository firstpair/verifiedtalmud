import VerifiedTalmud.Catalog

namespace Talmud.GenerationalSigns
open Catalog

/- SOURCE: Sanhedrin 97a:9.
MODELING: Project Rabbi Nehemiah's description onto the change of the whole kingdom, fruitful vines, costly wine and absence of rebuke. Treat the kingdom condition in the supporting saying as necessary only. No historical identification of the kingdom or timetable follows. -/

def description (p : Person) (arrival : Prop) (kingdom : Prop) (vines : Prop) (costly : Prop) (rebuke : Prop) := p=«rabbi-nehemiyah» ∧ (arrival → kingdom ∧ vines ∧ costly ∧ ¬rebuke)

def necessary (arrival : Prop) (kingdom : Prop) := arrival → kingdom

theorem strengthOfTheSupport (arrival : Prop) (kingdom : Prop) (vines : Prop) (costly : Prop) (rebuke : Prop) : description «rabbi-nehemiyah» arrival kingdom vines costly rebuke ↔ necessary arrival kingdom ∧ (arrival → ¬(¬vines ∨ ¬costly ∨ rebuke)) := by
  unfold description necessary at *
  grind

theorem noSufficiency (kingdom : Prop) (vines : Prop) (costly : Prop) (rebuke : Prop) : (∀ arrives : Prop, description «rabbi-nehemiyah» arrives kingdom vines costly rebuke) ↔ kingdom ∧ vines ∧ costly ∧ ¬rebuke := by
  unfold description
  constructor
  · intro h
    have := h True
    grind
  · grind

end Talmud.GenerationalSigns
