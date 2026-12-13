import VerifiedTalmud.Catalog

namespace Talmud.QuillJoints
open Catalog

/- SOURCE: Shabbat 80b:8.
MODELING: Parameterize Ashi’s unresolved alternatives by distances to the nearer and farther joints without deciding anatomical labels. -/

def reaches (p : Person) (length : Nat) (near : Nat) := p=«rav-ashi» ∧ near≤length

theorem disputedLengths (length : Nat) (near : Nat) (far : Nat) : near≤far → (¬(reaches «rav-ashi» length near ↔ reaches «rav-ashi» length far) ↔ near≤length ∧ length<far) := by
  unfold reaches at *
  grind

theorem robustConclusion (length : Nat) (near : Nat) (far : Nat) : near≤far → (reaches «rav-ashi» length near ∧ reaches «rav-ashi» length far ↔ far≤length) := by
  unfold reaches at *
  grind

end Talmud.QuillJoints
