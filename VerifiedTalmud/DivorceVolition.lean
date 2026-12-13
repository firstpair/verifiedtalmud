import VerifiedTalmud.Catalog

namespace Talmud.DivorceVolition
open Catalog
set_option autoImplicit false

def consistent (questioner : Person) (giver _receiver : Prop) :=
  questioner = «rabbi-yohanan-b-nuri» ∧ giver

theorem transpose (a b : Prop) :
    (consistent «rabbi-yohanan-b-nuri» a b ↔ consistent «rabbi-yohanan-b-nuri» b a) ↔ (a ↔ b) := by
  unfold consistent at *
  grind

theorem counterexample (a b : Prop) :
    (consistent «rabbi-yohanan-b-nuri» a b ∧ ¬consistent «rabbi-yohanan-b-nuri» b a) ↔ a ∧ ¬b := by
  unfold consistent at *
  grind

end Talmud.DivorceVolition
