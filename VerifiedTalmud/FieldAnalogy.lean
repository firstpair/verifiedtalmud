import VerifiedTalmud.Catalog

namespace Talmud.FieldAnalogy
open Catalog
set_option autoImplicit false

def field (p : Person) (c w : Prop) := (p=«rabbi-yose-b-chalafta» ∧ c ∧ ¬w) ∨ (p=«shimon-bar-yochai» ∧ w)

theorem separate (c w : Prop) (x : field «rabbi-yose-b-chalafta» c w ∨ field «shimon-bar-yochai» c w) : (field «shimon-bar-yochai» c w ↔ w) ∧ (field «rabbi-yose-b-chalafta» c w ↔ ¬w) := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» := by decide
  unfold field at *
  grind

theorem partialInfo (c : Prop) : (field «rabbi-yose-b-chalafta» c False ∧ field «shimon-bar-yochai» c True) ↔ c := by
  have distinct : «rabbi-yose-b-chalafta» ≠ «shimon-bar-yochai» := by decide
  unfold field at *
  grind

end Talmud.FieldAnalogy
