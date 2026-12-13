import VerifiedTalmud.Catalog

namespace Talmud.PassoverTwoOrders
open Catalog

/- SOURCE: Jerusalem Talmud Pesachim 5:2:5.
MODELING: In the debate, purification has higher sanctity while Passover is stricter on certain intentions. Test two proposed sufficient conditions for extending the owner requirement, one blocking transfer to a lower grade, the other invoking the extra intention restrictions. -/

def fromGrade (highSanctity : Prop) (owners : Prop) := highSanctity → owners

def fromIntent (extraIntent : Prop) (owners : Prop) := extraIntent → owners

theorem passoverSeparatesGrounds (highSanctity : Prop) (extraIntent : Prop) (owners : Prop) : fromGrade highSanctity owners ∧ ¬fromIntent extraIntent owners ↔ ¬highSanctity ∧ extraIntent ∧ ¬owners := by
  unfold fromGrade fromIntent at *
  grind

theorem whenNeitherCompels (highSanctity : Prop) (extraIntent : Prop) : (fromGrade highSanctity False ∧ fromIntent extraIntent False ∧ fromGrade highSanctity True ∧ fromIntent extraIntent True) ↔ ¬highSanctity ∧ ¬extraIntent := by
  unfold fromGrade fromIntent at *
  grind

end Talmud.PassoverTwoOrders
