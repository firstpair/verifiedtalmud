import VerifiedTalmud.Catalog

namespace Talmud.ReversibleAssembly
open Catalog

/- SOURCE: Bava Kamma 93b:6–8.
MODELING: Compare Abaye's account of coverage in the two texts. Count reversible assembly and permanent transformation as possible stages of the same history. Silence does not imply dissent. -/

def mishna (p : Person) (reversible : Prop) (permanent : Prop) := p=abaye ∧ (reversible ∨ permanent)

def baraita (permanent : Prop) := permanent

theorem addedCoverage (reversible : Prop) (permanent : Prop) : ¬(mishna abaye reversible permanent ↔ baraita permanent) ↔ reversible ∧ ¬permanent := by
  unfold mishna baraita at *
  grind

theorem effectOfDisassembly (permanent : Prop) : ¬(mishna abaye True permanent ↔ mishna abaye False permanent) ↔ ¬permanent := by
  unfold mishna at *
  grind

end Talmud.ReversibleAssembly
