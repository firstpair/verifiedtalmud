import VerifiedTalmud.Catalog

namespace Talmud.ReservedHornReports
open Catalog

/- SOURCE: Bava Kamma 78b:10–12.
MODELING: Test the two baraitot in Shimon ben Elazar's name for the mutually exclusive reservations of horn and fleece. Do not decide a combined reservation. -/

def first (p : Person) (horn : Prop) (fleece : Prop) := p=«rabbi-shimon-b-elazar» ∧ fleece ∧ ¬horn

def second (p : Person) (horn : Prop) (fleece : Prop) := p=rav ∧ ((horn ∧ ¬fleece) ∨ (fleece ∧ ¬horn))

theorem pressureOnAttribution (horn : Prop) (fleece : Prop) : second rav horn fleece ∧ ¬first «rabbi-shimon-b-elazar» horn fleece ↔ horn ∧ ¬fleece := by
  unfold first second at *
  grind

theorem sharedAward (horn : Prop) (fleece : Prop) : first «rabbi-shimon-b-elazar» horn fleece ∧ second rav horn fleece ↔ fleece ∧ ¬horn := by
  unfold first second at *
  grind

end Talmud.ReservedHornReports
