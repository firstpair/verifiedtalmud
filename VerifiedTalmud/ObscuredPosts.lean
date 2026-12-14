import VerifiedTalmud.Catalog

namespace Talmud.ObscuredPosts
open Catalog

/- SOURCE: Eruvin 93a:1–2.
MODELING: Test Abaye's reply to the attempted example of a new partition causing invalidity. A decisive example would require no loss of a prior partition. -/

def own (p : Person) (valid : Prop) := p=abaye ∧ valid

def reply (p : Person) (valid : Prop) (removed : Prop) := p=abaye ∧ (¬valid → removed)

def exampleTest (valid : Prop) (removed : Prop) (added : Prop) := added ∧ ¬removed ∧ ¬valid

theorem twoDefenses (valid : Prop) (removed : Prop) (added : Prop) : (own abaye valid ∨ reply abaye valid removed) → ¬exampleTest valid removed added := by
  unfold own reply exampleTest at *
  grind

theorem whyRemovalMatters (valid : Prop) (removed : Prop) (added : Prop) : added → ¬valid → (¬exampleTest valid removed added ↔ removed) := by
  unfold exampleTest at *
  grind

end Talmud.ObscuredPosts
