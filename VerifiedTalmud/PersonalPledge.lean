import VerifiedTalmud.Catalog

namespace Talmud.PersonalPledge
open Catalog
set_option autoImplicit false

def replacement (p : Person) (o l : Prop) := p=«shimon-bar-yochai» ∧ o ∧ l

theorem difference (o l : Prop) : l ∧ ¬replacement «shimon-bar-yochai» o l ↔ l ∧ ¬o := by
  unfold replacement at *
  grind

theorem switch (o l : Prop) (x : replacement «shimon-bar-yochai» o l) : o ∧ ¬replacement «shimon-bar-yochai» (¬o) l ∧ ¬replacement «shimon-bar-yochai» o False := by
  unfold replacement at *
  grind

end Talmud.PersonalPledge
