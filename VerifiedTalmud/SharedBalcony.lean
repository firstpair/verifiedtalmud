import VerifiedTalmud.Catalog

namespace Talmud.SharedBalcony
open Catalog

/- SOURCE: Eruvin 88a:9–13.
MODELING: Test Sheshet's answer to the objection. Use joint participation as excluding unauthorized use and let the return rule remove the alleged restriction only for unauthorized use. -/

def answer (p : Person) (joint : Prop) (unauthorized : Prop) := p=«rav-sheshet» ∧ joint ∧ ¬unauthorized

def returnRule (unauthorized : Prop) (restriction : Prop) := unauthorized → ¬restriction

theorem noContradiction (joint : Prop) (unauthorized : Prop) : answer «rav-sheshet» joint unauthorized → ∀ b : Prop, returnRule unauthorized b := by
  unfold answer returnRule at *
  grind

theorem missingCondition (unauthorized : Prop) (restriction : Prop) : restriction → (¬returnRule unauthorized restriction ↔ unauthorized) := by
  unfold returnRule at *
  grind

end Talmud.SharedBalcony
