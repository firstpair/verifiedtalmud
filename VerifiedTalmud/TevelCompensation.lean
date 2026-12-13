import VerifiedTalmud.Catalog

namespace Talmud.TevelCompensation
open Catalog
set_option autoImplicit false

def restitution (p : Person) (o g : Nat) := if p=«rabi» then o+g else o

theorem gap (o g : Nat) : restitution «rabi» o g-restitution «rabbi-yose-b-yehudah» o g=g := by
  have x : «rabbi-yose-b-yehudah» ≠ «rabi» := by decide
  simp [restitution,x]

theorem trade (o g x y : Nat) (h : restitution «rabi» o g=restitution «rabi» x y) : restitution «rabbi-yose-b-yehudah» o g<restitution «rabbi-yose-b-yehudah» x y ↔ y<g := by
  have z : «rabbi-yose-b-yehudah» ≠ «rabi» := by decide
  simp [restitution,z] at *
  omega

end Talmud.TevelCompensation
