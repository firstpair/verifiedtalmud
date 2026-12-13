import VerifiedTalmud.Catalog

namespace Talmud.ReversedTowels
open Catalog

/- SOURCE: Jerusalem Talmud Kilayim 9:2:1–3.
MODELING: Rav endorses the prohibitive result. Let reversed mean Eliezer’s assigned view in the disputed towel case is permissive in a variant. -/

def outcome (p : Person) (ban : Prop) := p=rav ∧ ban

def byName (reversed : Prop) (ban : Prop) := ban ↔ ¬reversed

theorem stableRuling (reversed : Prop) (ban : Prop) : (outcome rav ban ↔ byName reversed ban) ↔ ¬reversed := by
  unfold outcome byName at *
  grind

theorem noUniversalNameRule (ban : Prop) : outcome rav ban → ¬(byName True ban ∧ byName False ban) := by
  unfold outcome byName at *
  grind

end Talmud.ReversedTowels
