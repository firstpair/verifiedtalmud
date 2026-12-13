import VerifiedTalmud.Catalog

namespace Talmud.SymmachusCases
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 8:4:1–2.
MODELING: Test the broad reading of Sumkhos on the disputed excess between fields. Treat both uncertain and mixed certainty as doubt for this test alone. -/

def divides (p : Person) (buyer seller : Prop) := p=«sumkhos» ∧ (¬buyer ∨ ¬seller)
def listed (buyer seller : Prop) := ¬buyer ∧ ¬seller

theorem gap (b s : Prop) : divides «sumkhos» b s ∧ ¬listed b s ↔ ¬(b ↔ s) := by
  unfold divides listed at *
  grind

theorem subsetCase (b s : Prop) (h : listed b s) : divides «sumkhos» b s := by
  unfold divides listed at *
  grind

end Talmud.SymmachusCases
