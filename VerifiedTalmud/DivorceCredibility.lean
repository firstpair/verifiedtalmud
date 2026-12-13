import VerifiedTalmud.Catalog

namespace Talmud.DivorceCredibility
open Catalog

/- SOURCE: Nedarim 91a:3–5.
MODELING: Rava distinguishes the earlier credibility ruling by embarrassment. Model the reply that disclosing details may itself be embarrassing, without inferring a universal credibility test. -/

def divorceCredibility (p : Person) (direct : Prop) (details : Prop) (disclosure : Prop) := p=rava ∧ (direct ∨ (details ∧ disclosure))

theorem criterion (direct : Prop) (details : Prop) (disclosure : Prop) : divorceCredibility rava direct details disclosure ∧ ¬direct ↔ details ∧ disclosure ∧ ¬direct := by
  unfold divorceCredibility at *
  grind

theorem consequence (direct : Prop) (details : Prop) (disclosure : Prop) (h : ¬details ∨ ¬disclosure) : divorceCredibility rava direct details disclosure ↔ direct := by
  unfold divorceCredibility at *
  grind

end Talmud.DivorceCredibility
