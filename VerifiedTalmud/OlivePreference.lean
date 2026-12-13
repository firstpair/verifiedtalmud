import VerifiedTalmud.Catalog

namespace Talmud.OlivePreference
open Catalog

/- SOURCE: Sanhedrin 108b:16–17.
MODELING: Represent Eleazar's paired alternatives with additive scores on a common scale for provider and taste. The scale is a test of what the preference would imply, not a metric assigned by the passage. -/

def choice (p : Person) (divine : Nat) (human : Nat) (bitter : Nat) (sweet : Nat) := p=«rabbi-elazar-b-pedat» ∧ divine+bitter>human+sweet

theorem compensatingPreference (divine : Nat) (human : Nat) (bitter : Nat) (sweet : Nat) : bitter<sweet → (choice «rabbi-elazar-b-pedat» divine human bitter sweet ↔ sweet-bitter<divine-human) := by
  unfold choice at *
  grind

theorem reversingFlavors (divine : Nat) (human : Nat) (bitter : Nat) (sweet : Nat) : choice «rabbi-elazar-b-pedat» divine human bitter sweet → bitter≤sweet → choice «rabbi-elazar-b-pedat» divine human sweet bitter := by
  unfold choice at *
  grind

end Talmud.OlivePreference
