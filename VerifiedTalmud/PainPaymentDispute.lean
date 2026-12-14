import VerifiedTalmud.Catalog

namespace Talmud.PainPaymentDispute
open Catalog
set_option autoImplicit false

def account (p : Person) (b c s v : Nat) := p=«shimon-bar-yochai» ∧ (s=b ∧ v=b+c)

theorem gap (b c s v : Nat) (x : account «shimon-bar-yochai» b c s v) : v-s=c ∧ (s<v ↔ 0<c) := by
  unfold account at *
  grind

theorem distinct (b c s v : Nat) (x : account «shimon-bar-yochai» b c s v) : (v=s ↔ c=0) ∧ (v=c → b=0) := by
  unfold account at *
  grind

end Talmud.PainPaymentDispute
