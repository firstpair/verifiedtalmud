import VerifiedTalmud.Catalog

namespace Talmud.ContinuousAttention
open Catalog

/- SOURCE: Yoma 7b:6.
MODELING: Index moments by natural numbers and read always as attention whenever worn, on the interpretation given for Yehuda. Do not prescribe any interval. -/

def attentive (p : Person) (wear attend : Nat → Prop) := p=«rabbi-yehudah-b-ilai» ∧ ∀ t, wear t → attend t

theorem partialUse (wear : Nat → Prop) : (∃ n, ¬wear n) → attentive «rabbi-yehudah-b-ilai» wear wear ∧ ¬(∀ n, wear n) := by
  unfold attentive at *
  grind

theorem combiningIntervals (a : Nat → Prop) (b h : Nat → Prop) : attentive «rabbi-yehudah-b-ilai» (fun n => a n ∨ b n) h ↔ attentive «rabbi-yehudah-b-ilai» a h ∧ attentive «rabbi-yehudah-b-ilai» b h := by
  unfold attentive at *
  grind

end Talmud.ContinuousAttention
