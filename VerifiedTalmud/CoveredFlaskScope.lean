import VerifiedTalmud.Catalog

namespace Talmud.CoveredFlaskScope
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 8:3:21.
MODELING: Combine the prior inspection test with the distinction between Rabbi's refusal to invalidate all covers and Rabbi Mana's reading of the observed episode. Compare the two cases only. -/

def ordinary (p : Person) (checked : Prop) (covered : Prop) := p=rabi ∧ checked ∧ covered

def particular (checked : Prop) (seen : Prop) (covered : Prop) := checked ∧ covered ∧ ¬seen

theorem individualException (checked : Prop) (seen : Prop) (covered : Prop) : ¬(ordinary rabi checked covered ↔ particular checked seen covered) ↔ checked ∧ covered ∧ seen := by
  unfold ordinary particular at *
  grind

theorem limitOfTheEpisode (checked : Prop) (seen : Prop) (covered : Prop) : checked → ¬seen → ¬particular checked seen covered → ¬covered ∧ ¬ordinary rabi checked covered := by
  unfold ordinary particular at *
  grind

end Talmud.CoveredFlaskScope
