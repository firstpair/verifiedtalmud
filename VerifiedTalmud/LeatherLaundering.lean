import VerifiedTalmud.Catalog

namespace Talmud.LeatherLaundering
open Catalog

/- SOURCE: Zevachim 94a:8–10.
MODELING: Use Abaye's alignment of two schedules. Textile includes sackcloth, and hide is a separate class. The remaining case represents the vessel. -/

def sages (p : Person) (textile : Prop) (wash : Prop) := p=abaye ∧ (wash ↔ textile)

def others (p : Person) (textile : Prop) (hide : Prop) (wash : Prop) := p=abaye ∧ (wash ↔ textile ∨ hide)

theorem whatDistinguishesTheSources (textile : Prop) (hide : Prop) (wash : Prop) : ¬(sages abaye textile wash ↔ others abaye textile hide wash) ↔ hide ∧ ¬textile := by
  unfold sages others at *
  grind

theorem evidenceOfPractice (textile : Prop) (hide : Prop) (wash : Prop) : hide → ¬textile → ¬wash → sages abaye textile wash ∧ ¬others abaye textile hide wash := by
  unfold sages others at *
  grind

end Talmud.LeatherLaundering
