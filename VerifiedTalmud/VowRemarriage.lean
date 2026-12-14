import VerifiedTalmud.Catalog

namespace Talmud.VowRemarriage
open Catalog

/- SOURCE: Ketubot 74b:5–6.
MODELING: Only divorce on account of a vow. Compare the two conditional prohibitions with the sweeping prohibition reported for Elazar. -/

def publicity (p : Person) (known : Prop) := p=«rabbi-yehudah-b-ilai» ∧ known

def inquiry (p : Person) (requiresInquiry : Prop) := p=«rabbi-meir» ∧ requiresInquiry

theorem coincidentProhibitions (known : Prop) (requiresInquiry : Prop) : publicity «rabbi-yehudah-b-ilai» known ∧ inquiry «rabbi-meir» requiresInquiry ↔ known ∧ requiresInquiry := by
  unfold publicity inquiry at *
  grind

theorem separatingCases (known : Prop) (requiresInquiry : Prop) : ¬(publicity «rabbi-yehudah-b-ilai» known ↔ inquiry «rabbi-meir» requiresInquiry) ↔ known ∧ ¬requiresInquiry ∨ ¬known ∧ requiresInquiry := by
  unfold publicity inquiry at *
  grind

end Talmud.VowRemarriage
