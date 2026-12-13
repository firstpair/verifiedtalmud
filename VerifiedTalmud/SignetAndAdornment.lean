import VerifiedTalmud.Catalog

namespace Talmud.SignetAndAdornment
open Catalog

/- SOURCE: Shabbat 60a:2.
MODELING: Use Rava's classification of adornment as two complementary tests for the stated case. The labels describe the legal typology of this passage. -/

def division (p : Person) (signet : Prop) (man : Prop) (woman : Prop) := p=rava ∧ (man ↔ signet) ∧ (woman ↔ ¬signet)

theorem complementaryVerdicts (signet : Prop) (man : Prop) (woman : Prop) : division rava signet man woman → (man ∨ woman) ∧ ¬(man ∧ woman) := by
  unfold division at *
  grind

theorem effectOfAChangedFeature (signet : Prop) (man : Prop) (woman : Prop) : division rava signet man woman → division rava (¬signet) (¬man) (¬woman) ∧ ¬division rava (¬signet) man woman := by
  unfold division at *
  grind

end Talmud.SignetAndAdornment
