import VerifiedTalmud.Catalog

namespace Talmud.TreeLocation
open Catalog

/- SOURCE: Shabbat 4b:6–8.
MODELING: Use Abaye’s tree interpretation as a model of the dispute. For the two competing assignments use the domain of the trunk and the domain of the branch. No general inference about projection size. -/

def location (r p : Person) (trunk branch : Bool) := if r=abaye ∧ p=rabi then trunk else branch

theorem gap (t b : Bool) : location abaye rabi t b≠b ↔ t≠b := by
  simp [location]

theorem separate (t a b : Bool) (k : a ≠ b) : location abaye rabi t a ≠ a ∨ location abaye rabi t b ≠ b := by
  simp [location]; grind

end Talmud.TreeLocation
