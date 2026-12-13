import VerifiedTalmud.Catalog

namespace Talmud.FaultAndShame
open Catalog

/- SOURCE: Sanhedrin 55a:12–14.
MODELING: Sheshet cites the tree example against requiring both stumbling and disgrace. Isolate the proposed analogy before the counterargument. -/

def faultAndShame (p : Person) (fault : Prop) (shame : Prop) (requireBoth : Prop) := p=«rav-sheshet» ∧ (fault ∧ (requireBoth → shame))

theorem criterion (fault : Prop) (shame : Prop) : faultAndShame «rav-sheshet» fault shame False ∧ ¬faultAndShame «rav-sheshet» fault shame True ↔ fault ∧ ¬shame := by
  unfold faultAndShame at *
  grind

theorem consequence (fault : Prop) (shame : Prop) : (faultAndShame «rav-sheshet» fault shame False ↔ faultAndShame «rav-sheshet» fault shame True) ↔ (fault → shame) := by
  unfold faultAndShame at *
  grind

end Talmud.FaultAndShame
