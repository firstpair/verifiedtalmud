import VerifiedTalmud.Catalog

namespace Talmud.SaulElegy
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 9:9:1–2.
MODELING: Two interpretations of Saul’s elegy, deliberately left unattributed between Judah and Nehemiah. Test the explanations through the two examples of support, not the historical beneficiaries. -/

def explains (p : Person) (literal : Prop) (families : Prop) (scholars : Prop) := p=«king-saul» ∧ ((literal ∧ families) ∨ (¬literal ∧ scholars))

theorem criterion (literal : Prop) (families : Prop) (scholars : Prop) : (explains «king-saul» literal families scholars ∧ explains «king-saul» (¬literal) families scholars) ↔ families ∧ scholars := by
  unfold explains at *
  grind

theorem consequence (literal : Prop) (families : Prop) (scholars : Prop) : (explains «king-saul» literal families scholars ↔ explains «king-saul» (¬literal) families scholars) ↔ (families ↔ scholars) := by
  unfold explains at *
  grind

end Talmud.SaulElegy
