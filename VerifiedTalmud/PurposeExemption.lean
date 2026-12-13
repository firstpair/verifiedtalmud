import VerifiedTalmud.Catalog

namespace Talmud.PurposeExemption
open Catalog

/- SOURCE: Shabbat 107b:8.
MODELING: Rav attributes the exemption for work not needed for its own sake to Shimon. Do not make purpose the only condition of liability. -/

def principle (p : Person) (needed : Prop) (liable : Prop) := p=«shimon-bar-yochai» ∧ (¬needed → ¬liable)

theorem necessaryPurpose (needed : Prop) (liable : Prop) : principle «shimon-bar-yochai» needed liable → liable → needed := by
  unfold principle at *
  grind

theorem sufficiencyGap (needed : Prop) (liable : Prop) : principle «shimon-bar-yochai» needed liable ∧ ¬(needed → liable) ↔ needed ∧ ¬liable := by
  unfold principle at *
  grind

end Talmud.PurposeExemption
