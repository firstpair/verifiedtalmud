import VerifiedTalmud.Catalog

namespace Talmud.DanielAndJudah
open Catalog
set_option autoImplicit false

def claims (p : Person) (d c : Prop) := d ∧ (p=«daniel» ∨ ¬c)

theorem common (d c : Prop) (h : claims «daniel» d c) : claims «rabbi-shmuel-b-nahmani» d c ↔ ¬c := by
  have distinct : «daniel» ≠ «rabbi-shmuel-b-nahmani» := by decide
  unfold claims at *
  grind

theorem witness (d c : Prop) (h : c) (a : d) : claims «daniel» d c ∧ ¬claims «rabbi-shmuel-b-nahmani» d c := by
  have distinct : «daniel» ≠ «rabbi-shmuel-b-nahmani» := by decide
  unfold claims at *
  grind

end Talmud.DanielAndJudah
