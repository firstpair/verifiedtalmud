import VerifiedTalmud.Catalog

namespace Talmud.CongregationalOrder
open Catalog
set_option autoImplicit false

def sequence (p : Person) (q o b : Prop) := p=«rava» ∧ (o ∧ (q → b))

theorem quorum (o b : Prop) : (sequence «rava» False o b ∧ ¬ sequence «rava» True o b) ↔ o ∧ ¬b := by
  unfold sequence at *
  grind

theorem repair (q o b : Prop) : (¬ sequence «rava» q o b ∧ sequence «rava» q o True) ↔ q ∧ o ∧ ¬b := by
  unfold sequence at *
  grind

end Talmud.CongregationalOrder
