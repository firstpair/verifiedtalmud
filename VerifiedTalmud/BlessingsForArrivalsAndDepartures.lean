import VerifiedTalmud.Catalog
/-! 21b:15–16. The two inputs indicate presence at the opening and closing readings. Assume the listener hears the blessings when present. Assume attendance through at least one complete reading. The later arrangement covers late entry and early departure. -/
namespace Talmud.BlessingsForArrivalsAndDepartures
open Catalog

def paragraph15 : List String := ["אין", "פוחתין", "מהן", "ואין", "מוסיפין:", "תנא", "הפותח", "מברך", "לפניה", "והחותם", "מברך", "לאחריה"]
def paragraph16 : List String := ["והאידנא", "דכולהו", "מברכי", "לפניה", "ולאחריה", "היינו", "טעמא", "דתקינו", "רבנן", "גזירה", "משום", "הנכנסין", "ומשום", "היוצאין:"]

def words : List String := paragraph15 ++ paragraph16
abbrev heard (allReaders first last : Bool) := (allReaders || first, allReaders || last)

theorem textualCase (f l : Bool) :
    ((words.drop 6).take 6 = ["הפותח", "מברך", "לפניה", "והחותם", "מברך", "לאחריה"]) ∧
    (heard false f l = (true,true) ↔ f = true ∧ l = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

theorem consequence (f l : Bool) :
    ((words.drop 12).take 5 = ["והאידנא", "דכולהו", "מברכי", "לפניה", "ולאחריה"] ∧
     (words.drop 21).take 5 = ["גזירה", "משום", "הנכנסין", "ומשום", "היוצאין:"]) ∧
    (heard true f l ≠ heard false f l ↔ f = false ∨ l = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases l <;> decide

end Talmud.BlessingsForArrivalsAndDepartures
