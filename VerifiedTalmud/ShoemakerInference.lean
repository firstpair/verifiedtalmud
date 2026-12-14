import VerifiedTalmud.Catalog

namespace Talmud.ShoemakerInference
open Catalog

/- SOURCE: Pesachim 55b:3–4.
MODELING: Compare types of precedent sufficient for starting work. Start denotes a direct precedent and finish a repair precedent. The shoemaker is the stated disputed application. -/

def sages (start : Prop) := start

def yose (p : Person) (start : Prop) (finish : Prop) := p=«rabbi-yose-b-yehudah» ∧ (start ∨ finish)

theorem soleDifference (start : Prop) (finish : Prop) : ¬(yose «rabbi-yose-b-yehudah» start finish ↔ sages start) ↔ finish ∧ ¬start := by
  unfold sages yose at *
  grind

theorem practicalRepair (start : Prop) (finish : Prop) : finish → (yose «rabbi-yose-b-yehudah» start finish ↔ yose «rabbi-yose-b-yehudah» True finish) ∧ (sages True ↔ yose «rabbi-yose-b-yehudah» start finish) := by
  unfold sages yose at *
  grind

end Talmud.ShoemakerInference
