import VerifiedTalmud.Catalog

namespace Talmud.SacredSlice
open Catalog

/- SOURCE: Yevamot 81b:4–5.
MODELING: Two fixed mixtures of one piece with a hundred. The first contains impurity within one sacred kind. The second mixes a pure sacred piece with ordinary food. Observe whether both positions refuse nullification. -/

def agreesOnRefusal (p : Person) (sameSacred : Prop) := p=«rabbi-yehudah-b-ilai» ∧ ¬sameSacred
def admitsRatioRule (p : Person) (refuses : Nat → Prop) := ∀ same : Prop, agreesOnRefusal p same ↔ refuses 100

theorem impossible (rule : Nat → Prop) : ¬admitsRatioRule «rabbi-yehudah-b-ilai» rule := by
  intro h
  have one := h True
  have two := h False
  unfold agreesOnRefusal at *; grind

theorem identify (a b : Prop) : (agreesOnRefusal «rabbi-yehudah-b-ilai» a ↔ agreesOnRefusal «rabbi-yehudah-b-ilai» b) ↔ (a ↔ b) := by
  unfold agreesOnRefusal; grind

end Talmud.SacredSlice
