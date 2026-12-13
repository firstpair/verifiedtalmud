import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Yoma 5:6:7. Yishmael invokes absence of actual atonement. Akiva formulates the comparison with absence of capacity as well.
MODEL: Compare only the premise about the remainder, holding the initial offering fixed. Capacity need not imply current atonement.
-/
namespace Talmud.AtonementCapacity
open Catalog

def test (v : Person) (actual capable : Prop) := ¬actual ∧ (v=«rabbi-yishmael-b-elisha» ∨ v=«rabbi-akiva» ∧ ¬capable)

theorem criterion (a c : Prop) :
    test «rabbi-yishmael-b-elisha» a c ∧ ¬test «rabbi-akiva» a c ↔ ¬a ∧ c := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

theorem boundary (a c : Prop) :
    (test «rabbi-yishmael-b-elisha» a c ↔ test «rabbi-akiva» a c) ↔ (c → a) := by
  simp [test,«rabbi-yishmael-b-elisha»,«rabbi-akiva»] at * <;> grind

end Talmud.AtonementCapacity
