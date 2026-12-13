import VerifiedTalmud.Catalog

namespace Talmud.IntermediateAir
open Catalog

/- SOURCE: Jerusalem Talmud Shabbat 1:1:12.
MODELING: Rav distinguishes walking from throwing. Air counts as the intermediate domain on Ben Azzai’s view. Consider only this interruption. -/

def account (p : Person) (thrown : Prop) (treatAir : Prop) (liable : Prop) := p=rav ∧ (liable ↔ thrown ∧ ¬treatAir)

def discharge (p : Person) (treatAir : Prop) := p=«shimon-b-azzai» ∧ treatAir

theorem invariantExemption (thrown : Prop) (treatAir : Prop) (liable : Prop) : account rav thrown treatAir liable → discharge «shimon-b-azzai» treatAir → ¬liable := by
  unfold account discharge at *
  grind

theorem observableMode (thrown : Prop) (treatAir : Prop) (liable : Prop) : account rav thrown treatAir liable → ¬treatAir → (liable ↔ thrown) := by
  unfold account at *
  grind

end Talmud.IntermediateAir
