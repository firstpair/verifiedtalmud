import VerifiedTalmud.Catalog

namespace Talmud.ProduceQuantification
open Catalog
set_option autoImplicit false

def consistent (p : Person) (_stockMeasured exactGift : Prop) :=
  p = «rabbi-elazar-b-pedat» ∧ ¬exactGift

theorem independence (a b c : Prop) : consistent «rabbi-elazar-b-pedat» a c ↔ consistent «rabbi-elazar-b-pedat» b c := by
  unfold consistent at *
  grind

theorem mistake (m g : Prop) : (consistent «rabbi-elazar-b-pedat» m g ∧ ¬(¬m ∧ ¬g)) ↔ m ∧ ¬g := by
  unfold consistent at *
  grind

end Talmud.ProduceQuantification
