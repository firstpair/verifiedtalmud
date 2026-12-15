import VerifiedTalmud.Catalog
/-! 8b:6–7. The first flag marks that the money went to another person, the second that it was received on her behalf. Given to another she is not betrothed unless they receive it for her. Two: “my father” shows the force of the first clause, “your father” the force of the latter. -/
namespace Talmud.GiveTheMoneyToMyFather
open Catalog

def paragraph6 : List String := ["תנו", "רבנן", "התקדשי", "לי", "במנה", "תנם", "לאבא", "ולאביך", "אינה", "מקודשת", "על", "מנת", "שיקבלום", "לי", "מקודשת"]
def paragraph7 : List String := ["תנא", "אבא", "להודיעך", "כח", "דרישא", "תנא", "אביך", "להודיעך", "כח", "דסיפא"]

def words : List String := paragraph6 ++ paragraph7
abbrev betrothed (givenToOther onHerBehalf : Bool) : Bool := !givenToOther || onHerBehalf
abbrev clauses (mine yours : Bool) : Nat := (if mine then 1 else 0) + (if yours then 1 else 0)

theorem textualCase (g o : Bool) :
    ((words.drop 10).take 5 = ["על", "מנת", "שיקבלום", "לי", "מקודשת"]) ∧
    (betrothed g o = true ↔ g = false ∨ o = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases o <;> decide

theorem consequence  :
    ((words.drop 15).take 10 = ["תנא", "אבא", "להודיעך", "כח", "דרישא", "תנא", "אביך", "להודיעך", "כח", "דסיפא"]) ∧
    (clauses true true = 2 ∧ clauses true false = 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GiveTheMoneyToMyFather
