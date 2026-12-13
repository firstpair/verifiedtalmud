import VerifiedTalmud.Catalog

namespace Talmud.SelaComparison
open Catalog

/- SOURCE: Chullin 50b:10.
MODELING: Compare Geneiva’s two reported threshold formulations, assuming the size comparison is monotone. The pit illustration is not a unit conversion. -/

def inclusive (p : Person) (size : Nat) (sela : Nat) := p=«geniva» ∧ sela≤size

def strict (p : Person) (size : Nat) (sela : Nat) := p=«rabbi-chiyya-b-abba» ∧ sela<size

theorem exactDiscrepancy (size : Nat) (sela : Nat) : inclusive «geniva» size sela ∧ ¬strict «rabbi-chiyya-b-abba» size sela ↔ size=sela := by
  unfold inclusive strict at *
  grind

theorem aboveThePoint (size : Nat) (sela : Nat) (larger : Nat) : inclusive «geniva» size sela → 0<larger → strict «rabbi-chiyya-b-abba» (size+larger) sela := by
  unfold inclusive strict at *
  grind

end Talmud.SelaComparison
