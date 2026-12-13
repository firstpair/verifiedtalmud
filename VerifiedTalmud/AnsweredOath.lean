import VerifiedTalmud.Catalog

namespace Talmud.AnsweredOath
open Catalog
set_option autoImplicit false

def supported (report : Person) (own amen court : Prop) :=
  report = «rava» ∧ (own ∨ amen ∨ court)

theorem substitute (a c : Prop) :
    (supported «rava» False a c ↔ supported «rava» True False c) ↔ a ∨ c := by
  unfold supported at *
  grind

theorem decisive (own court : Prop) :
    (supported «rava» own True court ∧ ¬supported «rava» own False court) ↔
    ¬own ∧ ¬court := by
  unfold supported at *
  grind

end Talmud.AnsweredOath
