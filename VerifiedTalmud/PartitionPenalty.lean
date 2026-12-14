import VerifiedTalmud.Catalog

namespace Talmud.PartitionPenalty
open Catalog
set_option autoImplicit false

def limitRule (p : Person) (i t c : Prop) := p=«rav-nachman-b-yaakov» ∧ (t ∧ (c → t) ∧ (i → ¬c))

theorem penalty (i t c : Prop) (x : limitRule «rav-nachman-b-yaakov» i t c) (k : i) : t ∧ ¬c ∧ ¬(t → c) := by
  unfold limitRule at *
  grind

theorem restore (i t c : Prop) (x : limitRule «rav-nachman-b-yaakov» i t c) (k : c) : ¬i ∧ t := by
  unfold limitRule at *
  grind

end Talmud.PartitionPenalty
