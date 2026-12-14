import VerifiedTalmud.Catalog

namespace Talmud.SplitDesignation
open Catalog

/- SOURCE: Temurah 26a:5–6.
MODELING: Compare the shares of the animal under Meir and the proceeds under Yosei on the assumption of joint intent from the start. Normalize the total to two units of equal value. -/

def whole (p : Person) (unit : Nat) (burnt : Nat) (peace : Nat) := p=«rabbi-meir» ∧ burnt=unit+unit ∧ peace=0

def split (p : Person) (unit : Nat) (burnt : Nat) (peace : Nat) := p=«rabbi-yose-b-chalafta» ∧ burnt+peace=unit+unit ∧ burnt=peace

theorem equalSharesRecoverUnit (unit : Nat) (burnt : Nat) (peace : Nat) : split «rabbi-yose-b-chalafta» unit burnt peace → burnt=unit ∧ peace=unit := by
  unfold split at *
  grind

theorem coincidenceTest (unit : Nat) (burnt : Nat) (peace : Nat) : whole «rabbi-meir» unit burnt peace → (split «rabbi-yose-b-chalafta» unit burnt peace ↔ unit=0) := by
  unfold whole split at *
  grind

end Talmud.SplitDesignation
