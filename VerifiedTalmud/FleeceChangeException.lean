import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Bava Kamma 9:1:2. Yudan explains a leniency in paying the value at robbery where the distinction based on wool flakes is challenged.
MODEL: Compare the earlier processing explanation with an additional robbery exception. Assume flakes require bleaching, not conversely.
-/
namespace Talmud.FleeceChangeException
open Catalog

def test (v : Person) (leniency robbery bleached flakes : Prop) := v=«rabbi-yudan» ∧ (flakes → bleached) ∧ (flakes ∨ leniency ∧ robbery ∧ bleached)

theorem criterion (r b f : Prop) :
    test «rabbi-yudan» True r b f ∧ ¬test «rabbi-yudan» False r b f ↔ r ∧ b ∧ ¬f := by
  simp [test] at * <;> grind

theorem boundary (r f : Prop) :
    test «rabbi-yudan» True r True f ∧ ¬test «rabbi-yudan» True r False f ↔ r ∨ f := by
  simp [test] at * <;> grind

end Talmud.FleeceChangeException
