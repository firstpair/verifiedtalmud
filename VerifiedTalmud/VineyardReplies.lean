import VerifiedTalmud.Catalog

namespace Talmud.VineyardReplies
open Catalog
set_option autoImplicit false

def reconstruction (first second observer : Person)
    (plow prune : Nat) (reuse hiredAtVine : Prop) :=
  first = «rabbi-hiyya-b-zarnokei» ∧ second = «rabbi-shimon-b-yehotsadak» ∧
  observer = «rabbi-shimon-b-lakish» ∧ plow ≠ prune ∧
  ((plow < prune ∧ reuse) → hiredAtVine)

theorem order (a b : Nat)
    (h : reconstruction «rabbi-hiyya-b-zarnokei» «rabbi-shimon-b-yehotsadak»
      «rabbi-shimon-b-lakish» a b True False) : b < a := by
  unfold reconstruction at h
  grind

theorem missing_premise (a b : Nat) (h : a ≠ b) :
    reconstruction «rabbi-hiyya-b-zarnokei» «rabbi-shimon-b-yehotsadak»
      «rabbi-shimon-b-lakish» a b False False := by
  simp [reconstruction,h]

end Talmud.VineyardReplies
