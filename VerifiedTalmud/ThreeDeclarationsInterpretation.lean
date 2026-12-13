import VerifiedTalmud.Catalog

namespace Talmud.ThreeDeclarationsInterpretation
open Catalog

/- SOURCE: Jerusalem Talmud Taanit 2:1:16.
MODELING: Read Abbahu's three declarations as separate conditionals, without identifying an individual or supplying converse implications. -/

def claims (p : Person) (divine : Prop) (son : Prop) (ascent : Prop) (lies : Prop) (regret : Prop) (failure : Prop) := p=«rabbi-abahu» ∧ (divine → lies) ∧ (son → regret) ∧ (ascent → failure)

theorem elimination (divine : Prop) (son : Prop) (ascent : Prop) (lies : Prop) (regret : Prop) (failure : Prop) : claims «rabbi-abahu» divine son ascent lies regret failure → divine ∨ son ∨ ascent → ¬lies → ¬regret → ascent ∧ failure := by
  unfold claims at *
  grind

theorem diagnosticAmbiguity (divine : Prop) (son : Prop) (ascent : Prop) (lies : Prop) (regret : Prop) (failure : Prop) : claims «rabbi-abahu» divine son ascent lies regret failure → lies → failure → claims «rabbi-abahu» True False False lies regret failure ∧ claims «rabbi-abahu» False False True lies regret failure := by
  unfold claims at *
  grind

end Talmud.ThreeDeclarationsInterpretation
