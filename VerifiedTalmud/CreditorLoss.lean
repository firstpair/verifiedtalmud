import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Batra 107a:2. A creditor takes one brother's entire portion. Rav voids the division and Samuel treats recovery as waived. Compare 107a:3–4.
MODEL: Equal original shares, loss of one full share, surviving value 2n. Track net values only. Leave Rav Asi's mixed remedy out.
-/
namespace Talmud.CreditorLoss
open Catalog

def transfer (v : Person) (n : Nat) := if v = «rav» then n else 0
def burden (v : Person) (n : Nat) := (2*n - transfer v n, transfer v n)

theorem conservation (v : Person) (n : Nat) :
    (burden v n).1 + (burden v n).2 = 2*n := by
  unfold burden transfer
  split <;> simp <;> omega

theorem uniqueEqualizer (n t : Nat) :
    2*n - t = t ↔ t = transfer «rav» n := by
  simp [transfer]
  omega

theorem disagreement (n : Nat) :
    burden «rav» n = burden «shmuel-(amora)» n ↔ n = 0 := by
  simp [burden,transfer, «rav», «shmuel-(amora)»]
  omega

theorem oneSided (n : Nat) :
    (burden «shmuel-(amora)» n).1 = 2 * (burden «rav» n).1 := by
  simp [burden,transfer, «rav», «shmuel-(amora)»]
  omega

end Talmud.CreditorLoss
