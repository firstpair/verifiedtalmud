import VerifiedTalmud.Catalog

namespace Talmud.VisitingObserver
open Catalog

/- SOURCE: Chullin 3a:9–10.
MODELING: Rava distinguishes intermittent observation from the later acceptance test. Assume the later test is available where observation was lacking. -/

def visitingObserver (p : Person) (visits : Prop) (accepted : Prop) := p=rava ∧ (visits ∨ (¬visits ∧ accepted))

theorem criterion (visits : Prop) : visitingObserver rava visits True ∧ ¬visitingObserver rava visits False ↔ ¬visits := by
  unfold visitingObserver at *
  grind

theorem consequence (visits : Prop) (accepted : Prop) : ¬visitingObserver rava visits accepted ↔ ¬visits ∧ ¬accepted := by
  unfold visitingObserver at *
  grind

end Talmud.VisitingObserver
