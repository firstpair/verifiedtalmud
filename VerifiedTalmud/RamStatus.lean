import VerifiedTalmud.Catalog

namespace Talmud.RamStatus
open Catalog

/- SOURCE: Chullin 23a:5–7.
MODELING: Yohanan treats the intermediate animal as distinct but includes it in the ram libation rule. Test accounting with actual rams and intermediate animals only. Do not decide Bar Padda’s question. -/

def count (p : Person) (libations : Bool) (rams middle : Nat) := if p=«rabbi-yochanan-b-napacha» ∧ libations=true then rams+middle else rams

theorem excess (r m : Nat) : count «rabbi-yochanan-b-napacha» true r m - count «rabbi-yochanan-b-napacha» false r m = m := by
  simp [count]

theorem matchOnly (r m : Nat) : count «rabbi-yochanan-b-napacha» true r m = count «rabbi-yochanan-b-napacha» false r m ↔ m=0 := by
  simp [count]

end Talmud.RamStatus
