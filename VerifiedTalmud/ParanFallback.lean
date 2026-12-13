import VerifiedTalmud.Catalog

namespace Talmud.ParanFallback
open Catalog

/- SOURCE: Bava Kamma 38a:7.
MODELING: Alternative proof from Paran when the first verse is occupied by the expositions of Mattana and Yosef. Either route can support the conclusion independently. -/

def support (p : Person) (reserved : Prop) (second : Prop) := p=«rav-matenah» ∧ (¬reserved ∨ second)

theorem whenAlternativeMatters (reserved : Prop) : support «rav-matenah» reserved True ∧ ¬support «rav-matenah» reserved False ↔ reserved := by
  unfold support at *
  grind

theorem failureTest (reserved : Prop) (second : Prop) : ¬support «rav-matenah» reserved second ↔ reserved ∧ ¬second := by
  unfold support at *
  grind

end Talmud.ParanFallback
