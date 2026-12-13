import VerifiedTalmud.Catalog

namespace Talmud.OpeningForVow
open Catalog

/- SOURCE: Eruvin 64b:18.
MODELING: Model the opening Rabbi Yohanan reports for Rabban Gamliel. On the explanatory reading, learning the gravity would deter the maker. A valid release removes operative force, but merely finding an opening is not here treated as release. -/

def opening (p : Person) (vowed : Prop) (wouldPersist : Prop) := p=«rabbi-yochanan-b-napacha» ∧ vowed ∧ ¬wouldPersist

def effect (vowed : Prop) (released : Prop) (operative : Prop) := operative ↔ vowed ∧ ¬released

theorem pendingRelease (vowed : Prop) (wouldPersist : Prop) (released : Prop) (operative : Prop) : opening «rabbi-yochanan-b-napacha» vowed wouldPersist → effect vowed released operative → (operative ↔ ¬released) := by
  unfold opening effect at *
  grind

theorem openingsAndOutcomes (vowed : Prop) (wouldPersist : Prop) : opening «rabbi-yochanan-b-napacha» vowed wouldPersist → effect vowed False True ∧ effect vowed True False ∧ ¬effect vowed True True := by
  unfold opening effect at *
  grind

end Talmud.OpeningForVow
