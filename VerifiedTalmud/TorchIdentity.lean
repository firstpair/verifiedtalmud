import VerifiedTalmud.Catalog

namespace Talmud.TorchIdentity
open Catalog

/- SOURCE: Jerusalem Talmud Yevamot 16:6:4.
MODELING: Only the ordinary immediacy test in Johanan’s discussion of the lost writ. Count relevant passers without resolving exceptions for special marks or who qualifies. -/

def immediate (p : Person) (n : Nat) := p=«rabbi-yochanan-b-napacha» ∧ n<3

theorem edge (n : Nat) : immediate «rabbi-yochanan-b-napacha» n ∧ ¬immediate «rabbi-yochanan-b-napacha» (n+1) ↔ n=2 := by
  unfold immediate at *
  grind

theorem total (x y : Nat) (a : immediate «rabbi-yochanan-b-napacha» x) (b : immediate «rabbi-yochanan-b-napacha» y) : ¬immediate «rabbi-yochanan-b-napacha» (x+y) ↔ x+y=3 ∨ x+y=4 := by
  unfold immediate at *
  grind

/- SOURCE: Jerusalem Talmud Yevamot 16:6:1–2.
MODELING: Jonathan’s key records the unqualified name only, without assuming a period. Compare the town qualification with Abun’s response treating a cistern like a field. Assume a town or a field and test only whether lack of a human shadow is an obstacle. -/

def blocked (p : Person) (town pit shadow : Prop) :=
 ¬shadow ∧ ((p=«rabbi-yonatan») ∨ (p=«rabbi-abun-jerusalem» ∧ (¬town ∨ pit)))

theorem exceptionScope (t c s : Prop) : blocked «rabbi-yonatan» t c s ∧ ¬blocked «rabbi-abun-jerusalem» t c s ↔ t ∧ ¬c ∧ ¬s := by
  have h : «rabbi-abun-jerusalem» ≠ «rabbi-yonatan» := by decide
  unfold blocked; grind

theorem pitException (t c s : Prop) : blocked «rabbi-abun-jerusalem» t c s ∧ ¬(¬t ∧ ¬s) ↔ t ∧ c ∧ ¬s := by
  have h : «rabbi-abun-jerusalem» ≠ «rabbi-yonatan» := by decide
  unfold blocked; grind

end Talmud.TorchIdentity
