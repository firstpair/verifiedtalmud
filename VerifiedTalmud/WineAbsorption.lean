import VerifiedTalmud.Catalog

namespace Talmud.WineAbsorption
open Catalog

/- SOURCE: Jerusalem Talmud Terumot 10:2:1.
MODELING: Hot bread over a jar of terumah wine. Assume wheat and barley are the only alternatives. Represent the three opinions as permission sets. The cumin example concerns a different process. -/

def allows (p : Person) (barley : Prop) :=
  p = «rabbi-yehudah-b-ilai» ∨ (p = «rabbi-yose-b-chalafta» ∧ ¬barley)

theorem identifies (p : Person) :
    (allows p False ∧ ¬allows p True) ↔ p = «rabbi-yose-b-chalafta» := by
  have ne : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  unfold allows
  grind

theorem majority (b : Prop) :
    let y := allows «rabbi-yose-b-chalafta» b
    let j := allows «rabbi-yehudah-b-ilai» b
    let m := allows «rabbi-meir» b
    ((y ∧ j) ∨ (y ∧ m) ∨ (j ∧ m)) ↔ ¬b := by
  have n : «rabbi-yose-b-chalafta» ≠ «rabbi-yehudah-b-ilai» := by decide
  have o : «rabbi-meir» ≠ «rabbi-yehudah-b-ilai» := by decide
  have k : «rabbi-meir» ≠ «rabbi-yose-b-chalafta» := by decide
  simp [allows,n,o,k]

theorem noReverse (p : Person) (h : allows p True) : allows p False := by
  unfold allows at *
  grind

end Talmud.WineAbsorption
