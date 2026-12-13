import VerifiedTalmud.Catalog

namespace Talmud.TransferredOath
open Catalog
set_option autoImplicit false

def collection (p : Person) (d s c : Prop) := p=«rabbi-yose-b-chalafta» ∧ (c ∧ (¬s ∨ d))

theorem difference (s c : Prop) : (collection «rabbi-yose-b-chalafta» True s c ∧ ¬ collection «rabbi-yose-b-chalafta» False s c) ↔ s ∧ c := by
  unfold collection at *
  grind

theorem distinction (d s c : Prop) (h : collection «rabbi-yose-b-chalafta» d s c) (k : ¬d) : c ∧ ¬s := by
  unfold collection at *
  grind

end Talmud.TransferredOath
