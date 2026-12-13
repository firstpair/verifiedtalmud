import VerifiedTalmud.Catalog

namespace Talmud.SumkhosReasons
open Catalog

/- SOURCE: Eruvin 13b:6.
MODELING: Count arguments reported of Sumkhos by ruling and side. Treat each ruling as assigned to one of the two categories. Count argument occurrences without a claim of pairwise uniqueness. -/

def reasons (p : Person) (cases : Nat) := if p=«sumkhos» then 48*cases else 0

theorem totals (i j m n : Nat) : reasons «sumkhos» i + reasons «sumkhos» j = reasons «sumkhos» m + reasons «sumkhos» n ↔ i+j=m+n := by
  simp [reasons] <;> omega

theorem recover (i j m n : Nat) (u : j≤i) (v : n≤m) (h : reasons «sumkhos» (i+j) = reasons «sumkhos» (m+n)) (k : reasons «sumkhos» i - reasons «sumkhos» j = reasons «sumkhos» m - reasons «sumkhos» n) : i=m ∧ j=n := by
  simp [reasons] at *; omega

end Talmud.SumkhosReasons
