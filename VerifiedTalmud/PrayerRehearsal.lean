import VerifiedTalmud.Catalog

namespace Talmud.PrayerRehearsal
open Catalog

/- SOURCE: Rosh Hashanah 35a:7.
MODELING: Compare Elazar’s general wording with Abba’s scope for New Year, Atonement and other intermittent prayers. Test compliance with rehearsal before prayer. -/

def general (p : Person) (rehearsed : Prop) := p=«rabbi-elazar-b-pedat» ∧ rehearsed

def limited (p : Person) (rehearsed : Prop) (festival : Prop) (occasional : Prop) := p=«rabbi-abba» ∧ (festival ∨ occasional → rehearsed)

theorem routineException (rehearsed : Prop) (festival : Prop) (occasional : Prop) : limited «rabbi-abba» rehearsed festival occasional ∧ ¬general «rabbi-elazar-b-pedat» rehearsed ↔ ¬festival ∧ ¬occasional ∧ ¬rehearsed := by
  unfold general limited at *
  grind

theorem occasionalConvergence (rehearsed : Prop) (festival : Prop) (occasional : Prop) : occasional → (general «rabbi-elazar-b-pedat» rehearsed ↔ limited «rabbi-abba» rehearsed festival occasional) := by
  unfold general limited at *
  grind

end Talmud.PrayerRehearsal
