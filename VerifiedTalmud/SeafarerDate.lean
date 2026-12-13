import VerifiedTalmud.Catalog

namespace Talmud.SeafarerDate
open Catalog

/- SOURCE: Jerusalem Talmud Nedarim 3:6:1–2.
MODELING: Use an initially habitual seafarer becoming a land dweller at a specified tick after the vow. Assume that status persists until the prohibition starts. Leave children aside. -/

def covered (p : Person) (change start : Nat) := (p=«rabbi-yishmael-b-elisha» ∧ 0<change) ∨ (p=Person.akiva ∧ start<change)

theorem gap (c s : Nat) : covered «rabbi-yishmael-b-elisha» c s ∧ ¬covered Person.akiva c s ↔ 0<c ∧ c≤s := by
  have ne : «rabbi-yishmael-b-elisha» ≠ Person.akiva := by decide
  unfold covered; grind

theorem exampleCase (c : Nat) (h : c>0) : (covered «rabbi-yishmael-b-elisha» c 30 ∧ ¬covered Person.akiva c 30) ↔ c≤30 := by
  rw [gap]; omega

end Talmud.SeafarerDate
