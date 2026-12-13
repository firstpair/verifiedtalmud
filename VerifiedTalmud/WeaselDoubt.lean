import VerifiedTalmud.Catalog

namespace Talmud.WeaselDoubt
open Catalog

/- SOURCE: Pesachim 9a:6.
MODELING: Rava contrasts certain taking with merely possible consumption. Require certainty of removal to neutralize the observed taking on this ground. -/

def weaselDoubt (p : Person) (taken : Prop) (consumed : Prop) := p=rava ∧ (taken ∧ ¬consumed)

theorem criterion (taken : Prop) (consumed : Prop) (other : Prop) : weaselDoubt rava taken (consumed ∨ other) ↔ weaselDoubt rava taken consumed ∧ weaselDoubt rava taken other := by
  unfold weaselDoubt at *
  grind

theorem consequence (consumed : Prop) : weaselDoubt rava True consumed ∧ ¬weaselDoubt rava False consumed ↔ ¬consumed := by
  unfold weaselDoubt at *
  grind

end Talmud.WeaselDoubt
