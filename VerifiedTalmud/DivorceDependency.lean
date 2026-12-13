import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 3:5:3. Rabbi Hoshaia and the Patriarch raise a future betrothal after divorce. A stranger’s intervening proposal sharpens the issue of another person’s will.
MODEL: Test dependence only. Count the proposed condition as within the proposer’s control when every required act is his or already completed. The passage asks a question.
-/
namespace Talmud.DivorceDependency
open Catalog

def test (v : Person) (same divorced consent : Prop) := v=«rabbi-oshaya» ∧ consent ∧ (same ∨ divorced)

theorem criterion (d c : Prop) :
    test «rabbi-oshaya» True d c ∧ ¬test «rabbi-oshaya» False d c ↔ c ∧ ¬d := by
  simp [test] at * <;> grind

theorem boundary (s c : Prop) :
    (∀ d : Prop, test «rabbi-oshaya» s d c) ↔ c ∧ s := by
  constructor
  · intro h
    simpa [test,and_comm] using h False
  · intro h d
    simp [test,h.1,h.2]

end Talmud.DivorceDependency
