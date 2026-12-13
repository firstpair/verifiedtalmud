import VerifiedTalmud.Catalog

/-!
SOURCE: Bava Metzia 74a:2. Rava distinguishes pooled purchase money from three sealed contributions.
MODEL: Record participation rather than fractional shares. Assume a purchase for one contributor and full pooling or full separation, without intermediate cases.
-/
namespace Talmud.PooledMandate
open Catalog

def included (v : Person) (sealed designated : Prop) :=
  v=«rava» ∧ (¬sealed ∨ designated)

theorem detect (s : Prop) :
    (∀ d, included «rava» s d) ↔ ¬s := by
  constructor
  · intro h; simpa [included] using h False
  · intro h d; simp [included,h]

theorem evidence (d : Prop) :
    (∀ s, included «rava» s d) ↔ d := by
  constructor
  · intro h; simpa [included] using h True
  · intro h s; simp [included,h]

end Talmud.PooledMandate
