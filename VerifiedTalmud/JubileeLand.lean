import VerifiedTalmud.Catalog

namespace Talmud.JubileeLand
open Catalog

/- SOURCE: Arakhin 29a:17–19.
MODELING: Use Shimon’s Jubilee prerequisite for dedicated fields with the answer classifying foreign land as movables. Absence of this obstacle is not a complete validity ruling. -/

def blocked (p : Person) (land : Prop) (domestic : Prop) (jubilee : Prop) := p=«shimon-bar-yochai» ∧ land ∧ domestic ∧ ¬jubilee

theorem geographicException (land : Prop) (domestic : Prop) (jubilee : Prop) : land ∧ ¬jubilee ∧ ¬blocked «shimon-bar-yochai» land domestic jubilee ↔ land ∧ ¬domestic ∧ ¬jubilee := by
  unfold blocked at *
  grind

theorem movableAnalogy (jubilee : Prop) : blocked «shimon-bar-yochai» True False jubilee ↔ blocked «shimon-bar-yochai» False True jubilee := by
  unfold blocked at *
  grind

end Talmud.JubileeLand
