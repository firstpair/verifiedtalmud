import VerifiedTalmud.Catalog

namespace Talmud.FoundProceeds
open Catalog

/- SOURCE: Jerusalem Talmud Bava Metzia 2:8:1.
MODELING: Use the stated link between permission to use the proceeds of a sold find and liability for their loss. The amount is an integral loss. Actual use is not assumed. -/

def owed (p : Person) (loss : Nat) := if p=«rabbi-tarfon» then loss else 0

theorem separation (n : Nat) :
    (owed «rabbi-tarfon» n ≠ owed Person.akiva n) ↔ 0<n := by
  have ne : Person.akiva ≠ «rabbi-tarfon» := by decide
  simp [owed,ne]
  omega

theorem aggregate (a b : Nat) :
    owed «rabbi-tarfon» (a+b) - owed Person.akiva (a+b) =
    (owed «rabbi-tarfon» a - owed Person.akiva a) + (owed «rabbi-tarfon» b - owed Person.akiva b) := by
  have ne : Person.akiva ≠ «rabbi-tarfon» := by decide
  simp [owed,ne]

theorem cap (bound limit : Nat) :
    (∀ n, n≤bound → owed «rabbi-tarfon» n ≤ limit) ↔ bound≤limit := by
  constructor
  · intro f
    simpa [owed] using f bound (by omega)
  · intro h n e
    simp [owed]
    omega

end Talmud.FoundProceeds
