import VerifiedTalmud.Catalog

namespace Talmud.ClaimPriority
open Catalog
set_option autoImplicit false

structure Claim where
  fixed : Prop
  survives : Prop

def prefers (explainer speaker : Person) (a b : Claim) :=
  explainer = «rav-pappa» ∧ speaker = «shimon-bar-yochai» ∧ a.fixed ∧ ¬b.fixed

def sages (a b : Claim) := a.survives ∧ ¬b.survives

theorem opposed (a b : Claim) :
    (prefers «rav-pappa» «shimon-bar-yochai» a b ∧ sages b a) ↔
    (a.fixed ∧ ¬a.survives) ∧ (¬b.fixed ∧ b.survives) := by
  unfold prefers sages
  grind

theorem no_reversal (a b : Claim) (h : a.fixed → a.survives)
    (ha : prefers «rav-pappa» «shimon-bar-yochai» a b) :
    ¬sages b a := fun hb => hb.2 (h ha.2.2.1)

end Talmud.ClaimPriority
