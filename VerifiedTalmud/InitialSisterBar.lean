import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yevamot 3:11:1-2. Rabbi Yoḥanan distinguishes the sisters cases. Here an actual marriage barred the sister at the initial death.
MODEL: Use the mishna’s order with a strict interval. The rule being tested is the survival of an initial bar.
-/
namespace Talmud.InitialSisterBar
open Catalog

def test (v : Person) (brother wife now : Nat) := v=«rabbi-yochanan-b-napacha» ∧ brother<wife ∧ brother≤now

theorem criterion (b w t : Nat) (h : w≤t) :
    test «rabbi-yochanan-b-napacha» b w t ↔ b<w := by
  simp [test] at * <;> grind

theorem boundary (b w t k : Nat) (h : test «rabbi-yochanan-b-napacha» b w t) :
    test «rabbi-yochanan-b-napacha» b w (t+k) ∧ ¬test «rabbi-yochanan-b-napacha» w b (t+k) := by
  simp [test] at * <;> grind

end Talmud.InitialSisterBar
