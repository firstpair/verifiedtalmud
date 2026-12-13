import VerifiedTalmud.Catalog

namespace Talmud.AppraisalSource
open Catalog

/- SOURCE: Temurah 27a:15–19.
MODELING: Assume a valid transfer in the disputed appraisal case without deciding the Gemara’s challenges to particular valuations. Count the shortfall in common value units. Include the rabbinic obligation only when computing the full assessment. -/

def supplement (p : Person) (full : Bool) (sacred received : Nat) := if p=«rabbi-shimon-b-lakish» ∨ full=true then sacred-received else 0

theorem difference (s r : Nat) : supplement «rabbi-shimon-b-lakish» false s r ≠ supplement «rabbi-yochanan-b-napacha» false s r ↔ r<s := by
  have ne : «rabbi-yochanan-b-napacha» ≠ «rabbi-shimon-b-lakish» := by decide
  simp [supplement,ne]; omega

theorem recovered (s r : Nat) : r+supplement «rabbi-yochanan-b-napacha» true s r=max s r ∧ r+supplement «rabbi-shimon-b-lakish» true s r=max s r := by
  simp [supplement]; omega

end Talmud.AppraisalSource
