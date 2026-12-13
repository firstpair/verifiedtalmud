import VerifiedTalmud.Catalog

namespace Talmud.AlternatingSandals
open Catalog

/- SOURCE: Shabbat 112a:6–7.
MODELING: Compare Abaye’s initial and revised responses. Assume permission excludes liability. The owner is Judah brother of Sala, without further identification. -/

def initial (p : Person) (liable : Prop) := p=abaye ∧ liable

def reply (p : Person) (shared : Prop) (allowed : Prop) := p=abaye ∧ (shared → allowed)

def consistent (liable : Prop) (allowed : Prop) := allowed → ¬liable

theorem newEvidence (shared : Prop) (liable : Prop) (allowed : Prop) : shared → reply abaye shared allowed → consistent liable allowed → allowed ∧ ¬initial abaye liable := by
  unfold initial reply consistent at *
  grind

theorem incompatibleReadings (shared : Prop) (liable : Prop) (allowed : Prop) : initial abaye liable → consistent liable allowed → (reply abaye shared allowed ↔ ¬shared ∧ ¬allowed) := by
  unfold initial reply consistent at *
  grind

end Talmud.AlternatingSandals
