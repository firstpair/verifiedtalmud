import VerifiedTalmud.Catalog

namespace Talmud.ShardThresholds
open Catalog
set_option autoImplicit false

def criterion (p : Person) (b f w : Prop) := p=«rabbi-yehudah-b-ilai» ∧ b ∨ p=«rabbi-meir» ∧ f ∨ p=«rabbi-yose-b-chalafta» ∧ w

theorem split (b f w : Prop) (h : ¬(f ↔ w)) : ¬(criterion «rabbi-meir» b f w ↔ criterion «rabbi-yose-b-chalafta» b f w) := by
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  have c : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  have d : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold criterion at *
  grind

theorem outlier (b f w : Prop) (h : ¬(f ↔ w)) : (criterion «rabbi-yehudah-b-ilai» b f w ↔ criterion «rabbi-meir» b f w) ↔ ¬(criterion «rabbi-yehudah-b-ilai» b f w ↔ criterion «rabbi-yose-b-chalafta» b f w) := by
  have a : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  have c : «rabbi-yehudah-b-ilai» ≠ «rabbi-yose-b-chalafta» := by decide
  have d : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  unfold criterion at *
  grind

end Talmud.ShardThresholds
