import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Kiddushin 1:3:4. The passage distinguishes כסף from שקלים, then
raises an objection. Do not apply the shekel schedule to every payment.
MODEL: values in tetradrachmas for the shekel schedule only. The floor for
buying a field is modeled separately, in fractions of a perutah.
-/

namespace Talmud.SilverExceptions
open Catalog

inductive Collection where | torah | prophets | writings
  deriving DecidableEq

def baseline (book : Collection) : Nat :=
  match book with
  | .torah => 1
  | .prophets => 24
  | .writings => 100 * 24

def reading (sage payee : Person) (book : Collection) (units : Nat) : Nat :=
  if sage = «rabbi-yehudah-b-pazi» ∧ payee = «efron» ∧ book = .torah
    then 2400 * units else baseline book * units

theorem exactScope (recipient : Person) (book : Collection) (n : Nat) :
    reading «rabbi-yehudah-b-pazi» recipient book n ≠
      reading «rabbi-chanina-b-chama» recipient book n ↔
      recipient = «efron» ∧ book = .torah ∧ n > 0 := by
  cases book <;> simp [reading, baseline, «rabbi-yehudah-b-pazi», «rabbi-chanina-b-chama»]
  intro _
  omega

theorem ephronExcess (n : Nat) :
    reading «rabbi-yehudah-b-pazi» «efron» .torah n =
    reading «rabbi-chanina-b-chama» «efron» .torah n + 2399*n := by
  simp [reading, baseline, «rabbi-yehudah-b-pazi», «rabbi-chanina-b-chama»]
  omega

theorem sameAggregate (a b : Nat) :
    reading «rabbi-yehudah-b-pazi» «efron» .torah a =
    reading «rabbi-yehudah-b-pazi» «efron» .prophets b ↔ b = 100*a := by
  simp [reading, baseline]
  omega

def fieldFloor (source : Person) (unitsPerCoin offer : Nat) :=
  (source = «rabbi-mana-(i)» ∨ source = «rabbi-yochanan-b-napacha») ∧
  unitsPerCoin ≤ offer

theorem pooledFloor (p x y : Nat) :
    (fieldFloor «rabbi-mana-(i)» p (x+y) ∧
    ¬fieldFloor «rabbi-yochanan-b-napacha» p y) ↔
      p-x ≤ y ∧ y < p := by
  simp [fieldFloor]
  omega

end Talmud.SilverExceptions
