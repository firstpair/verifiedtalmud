import VerifiedTalmud.Catalog
import VerifiedTalmud.SuccessorOrder
/-! 136b:8–9. Compare the clauses Yoḥanan puts to Resh Lakish with the independent witness at 129b:4. -/
namespace Talmud.RepeatedSuccession
open Catalog

def ordinary : List String := ["מת", "ראשון", "קנה", "שני", "מת", "שני", "קנה", "שלישי"]
def early : List String := ["מת", "שני", "בחיי", "ראשון", "יחזרו", "נכסים", "ליורשי", "ראשון"]

open SuccessorOrder
def objection (p q : Person) (a b : Nat) :=
  if p = «rabbi-yochanan-b-napacha» ∧ q = «rabbi-shimon-b-lakish» then
    if b < a then some Destination.firstHeirs else if a < b then some .third else none
  else none
theorem wording : orderText.take 8 = ordinary ∧ orderText.drop 9 = early ∧
    objection «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» 2 1 = some .firstHeirs := by decide
theorem compare (a b : Nat) : objection «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b = result a b := by
  simp [objection,result]; grind
theorem noSkip (a b : Nat) (h : b < a) :
    objection «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» a b ≠ some .third ∧ objection «rabbi-yochanan-b-napacha» «rabbi-shimon-b-lakish» b a = some .third := by
  rw [compare,compare]; simp [result,h,Nat.not_lt_of_ge (Nat.le_of_lt h)]

end Talmud.RepeatedSuccession
