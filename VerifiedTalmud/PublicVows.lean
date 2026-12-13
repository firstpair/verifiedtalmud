import VerifiedTalmud.Catalog

namespace Talmud.PublicVows
open Catalog

/- SOURCE: Jerusalem Talmud Gittin 4:7:1.
MODELING: Compare only the two tests for barring remarriage after a divorce because of a vow. Distinguish public knowledge and the need for investigation as independent facts. -/

def bars (p : Person) (known inquiry : Prop) :=
  (p=«rabbi-yehudah-b-ilai» ∧ known) ∨ (p=«rabbi-meir» ∧ inquiry)

theorem agree (a b : Prop) : (bars «rabbi-yehudah-b-ilai» a b ↔ bars «rabbi-meir» a b) ↔ (a ↔ b) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold bars; grind

theorem independent : (bars «rabbi-yehudah-b-ilai» True False ∧ ¬bars «rabbi-meir» True False) ∧ (bars «rabbi-meir» False True ∧ ¬bars «rabbi-yehudah-b-ilai» False True) := by
  have ne : «rabbi-yehudah-b-ilai» ≠ «rabbi-meir» := by decide
  unfold bars; grind

end Talmud.PublicVows
