import VerifiedTalmud.Catalog

namespace Talmud.PrivateDoubt
open Catalog
set_option autoImplicit false

def publicInference (p : Person) (k d : Prop) := p=«shimon-b-zoma» ∧ (k → d)

theorem test (k d : Prop) (x : publicInference «shimon-b-zoma» k d) (h : k) : d ∧ ¬(k ∧ ¬d) ∧ ¬ publicInference «shimon-b-zoma» k (¬d) := by
  unfold publicInference at *
  grind

theorem direction (d : Prop) : publicInference «shimon-b-zoma» False d ∧ (publicInference «shimon-b-zoma» True d ↔ d) ∧ ¬(publicInference «shimon-b-zoma» True d ∧ ¬ publicInference «shimon-b-zoma» False d) := by
  unfold publicInference at *
  grind

end Talmud.PrivateDoubt
