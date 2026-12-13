import VerifiedTalmud.Catalog

namespace Talmud.MustardObjection
open Catalog

/- SOURCE: Bava Batra 18a:15.
MODELING: Yose’s mustard argument rebuts a unilateral demand by pointing to reciprocal harm. Test the objection rather than settling liability. -/

def mustardObjection (p : Person) (demand : Prop) (threatened : Prop) (reciprocal : Prop) := p=«rabbi-yose-b-chalafta» ∧ (demand ∧ threatened ∧ ¬reciprocal)

theorem criterion (demand : Prop) (threatened : Prop) (reciprocal : Prop) : demand ∧ threatened ∧ ¬mustardObjection «rabbi-yose-b-chalafta» demand threatened reciprocal ↔ demand ∧ threatened ∧ reciprocal := by
  unfold mustardObjection at *
  grind

theorem consequence (demand : Prop) (threatened : Prop) (reciprocal : Prop) : ¬(mustardObjection «rabbi-yose-b-chalafta» demand threatened reciprocal ∧ mustardObjection «rabbi-yose-b-chalafta» demand reciprocal threatened) := by
  unfold mustardObjection at *
  grind

end Talmud.MustardObjection
