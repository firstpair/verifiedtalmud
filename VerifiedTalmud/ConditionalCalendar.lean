import VerifiedTalmud.Catalog

namespace Talmud.ConditionalCalendar
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 6:8:9.
MODELING: Rabbi’s assertion about Nisan compared to a conditional about an extended month. Distinguish hypothetical wording from existential testimony. -/

def claim (p : Person) (long : Prop) := p=rabi ∧ ¬long

def conditional (long : Prop) (consequence : Prop) := long → consequence

theorem noContradiction (long : Prop) (consequence : Prop) : claim rabi long → conditional long consequence := by
  unfold claim conditional at *
  grind

theorem actualityNeeded (long : Prop) (consequence : Prop) : (¬conditional long consequence → ¬claim rabi long) ∧ (conditional False consequence ∧ claim rabi False) := by
  unfold claim conditional at *
  grind

end Talmud.ConditionalCalendar
