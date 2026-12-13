import VerifiedTalmud.Catalog

namespace Talmud.BathDisposition
open Catalog

/- SOURCE: Niddah 2b:17–18.
MODELING: Track counts of public and private immersions in the disputed interval. Keep pending status distinct from definite impurity. -/

def pending (p : Option Person) (priv : Nat) := if p=some «shimon-bar-yochai» then priv else 0
def pureCount (p : Option Person) (pub : Nat) := if p=some «shimon-bar-yochai» then pub else 0

theorem account (a b : Nat) : pureCount (some «shimon-bar-yochai») a + pending (some «shimon-bar-yochai») b = a+b := by
  simp [pureCount,pending]

theorem hidden (a b : Nat) : (pureCount (some «shimon-bar-yochai») a = pureCount none a ∧ pending (some «shimon-bar-yochai») b ≠ pending none b) ↔ a=0 ∧ 0<b := by
  simp [pureCount,pending] <;> omega

end Talmud.BathDisposition
