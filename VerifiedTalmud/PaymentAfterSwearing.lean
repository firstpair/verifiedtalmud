import VerifiedTalmud.Catalog

namespace Talmud.PaymentAfterSwearing
open Catalog

/- SOURCE: Bava Kamma 108a:12–16.
MODELING: Test whether the bailee receives double payment after the thief is identified. The combined case has oath before payment. Compare Abaye's first-clause and Rava's second-clause inferences. -/

def firstRule (p : Person) (paid : Prop) (swore : Prop) := p=abaye ∧ paid ∧ ¬swore

def lastRule (p : Person) (paid : Prop) := p=rava ∧ paid

theorem soleDivergence (paid : Prop) (swore : Prop) : lastRule rava paid ∧ ¬firstRule abaye paid swore ↔ paid ∧ swore := by
  unfold firstRule lastRule at *
  grind

theorem commonRefusal (paid : Prop) (swore : Prop) : paid ∨ swore → (¬lastRule rava paid ∧ ¬firstRule abaye paid swore ↔ swore ∧ ¬paid) := by
  unfold firstRule lastRule at *
  grind

end Talmud.PaymentAfterSwearing
