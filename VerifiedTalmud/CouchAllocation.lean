import VerifiedTalmud.Catalog

namespace Talmud.CouchAllocation
open Catalog

/- SOURCE: Megillah 12a:13.
MODELING: Encode couch materials as the presence of gold on the body and gold on the feet. Model Judah’s grading by the body material alone. No inference about guests’ actual mental states. -/

def goldBody (p : Person) (rank : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∧ rank

def mixed (p : Person) (body feet : Prop) :=
  p = «rabbi-nehemiyah» ∧ ¬ body ∧ feet

theorem visible (a b : Prop) :
    ¬ (goldBody «rabbi-yehudah-b-ilai» a ↔ goldBody «rabbi-yehudah-b-ilai» b) ↔
    ¬ (a ↔ b) := by
  simp [goldBody]

theorem commonMaterial (body feet : Nat → Prop)
    (h : ∀ i, mixed «rabbi-nehemiyah» (body i) (feet i)) (a b : Nat) :
    (body a ↔ body b) ∧ (feet a ↔ feet b) := by
  have x := h a
  have y := h b
  unfold mixed at x y
  grind

theorem incompatible (rank feet : Nat → Prop) :
    (∀ i, mixed «rabbi-nehemiyah» (goldBody «rabbi-yehudah-b-ilai» (rank i)) (feet i)) ↔
    ∀ i, ¬ rank i ∧ feet i := by
  simp [mixed,goldBody]

end Talmud.CouchAllocation
