import VerifiedTalmud.Catalog

namespace Talmud.UniqueWhiteMark
open Catalog

/- SOURCE: Shevuot 6b:3.
MODELING: Use Abaye's exclusive superlative reading as a strict ranking above two other shades on an increasing brightness scale. No order between the lesser two is assumed. -/

def strongest (p : Person) (mark : Nat) (other : Nat) (third : Nat) := p=abaye ∧ other<mark ∧ third<mark

theorem minimumRank (mark : Nat) (other : Nat) (third : Nat) : strongest abaye mark other third → other≠third → 2≤mark := by
  unfold strongest at *
  grind

theorem ambiguousLesserOrder (mark : Nat) (other : Nat) (third : Nat) : strongest abaye mark other third → other<third → strongest abaye mark third other ∧ other+1<mark := by
  unfold strongest at *
  grind

end Talmud.UniqueWhiteMark
