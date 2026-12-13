import VerifiedTalmud.Catalog

namespace Talmud.ChamberMeaning
open Catalog

/- SOURCE: Nedarim 18b:5–6.
MODELING: For teruma compare the default readings, agreeing that a chamber reference binds while an agricultural reference does not. Let vague indicate absence of an expressed referent. -/

def chamberMeaning (p : Person) (chamber : Prop) (vague : Prop) (galilee : Prop) :=
 (p=«rabbi-meir» ∧ (chamber ∨ vague)) ∨ (p=«rabbi-yehudah-b-ilai» ∧ (chamber ∨ (vague ∧ ¬galilee)))

theorem contrast (chamber : Prop) (vague : Prop) (galilee : Prop) : chamberMeaning «rabbi-meir» chamber vague galilee ∧ ¬chamberMeaning «rabbi-yehudah-b-ilai» chamber vague galilee ↔ ¬chamber ∧ vague ∧ galilee := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold chamberMeaning; grind

theorem intersection (chamber : Prop) (vague : Prop) (galilee : Prop) : chamberMeaning «rabbi-meir» chamber vague galilee ∧ chamberMeaning «rabbi-yehudah-b-ilai» chamber vague galilee ↔ chamber ∨ vague ∧ ¬galilee := by
  have ne : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold chamberMeaning; grind

end Talmud.ChamberMeaning
