import VerifiedTalmud.Catalog
/-! 19b:9–11. For each size the explicit purposes give contrary rulings on impurity and roofing. Only the unassigned mat can receive the two inferred defaults. Read the first clause for a large mat and the second for a small one. The size default yields to an express purpose. -/
namespace Talmud.TheUnassignedMatAndItsSize
open Catalog

def paragraph9 : List String := ["גמ׳", "הא", "גופה", "קשיא", "אמרת", "עשאה", "לשכיבה", "מקבלת", "טומאה", "ואין", "מסככין", "בה", "טעמא", "דעשאה", "לשכיבה", "הא", "סתמא", "לסיכוך"]
def paragraph10 : List String := ["והדר", "תני", "לסיכוך", "מסככין", "בה", "ואינה", "מקבלת", "טומאה", "טעמא", "דעשאה", "לסיכוך", "הא", "סתמא", "לשכיבה"]
def paragraph11 : List String := ["הא", "לא", "קשיא", "כאן", "בגדולה", "כאן", "בקטנה"]

def words : List String := paragraph9 ++ paragraph10 ++ paragraph11
inductive Purpose where
  | sleep | roof | openUse
  deriving DecidableEq
def forRoof (large : Bool) : Purpose → Bool
  | .roof => true
  | .sleep => false
  | .openUse => large
def susceptible (large : Bool) (p : Purpose) := !forRoof large p

theorem textualCase (large : Bool) :
    ((words.drop 5).take 7 = ["עשאה", "לשכיבה", "מקבלת", "טומאה", "ואין", "מסככין", "בה"] ∧
     (words.drop 15).take 3 = ["הא", "סתמא", "לסיכוך"] ∧
     (words.drop 20).take 6 = ["לסיכוך", "מסככין", "בה", "ואינה", "מקבלת", "טומאה"] ∧
     (words.drop 29).take 3 = ["הא", "סתמא", "לשכיבה"]) ∧
    (forRoof large .roof = true ∧ susceptible large .sleep = true ∧ forRoof true .openUse ≠ forRoof false .openUse) := by
  refine ⟨by decide, ?_⟩
  cases large <;> decide

theorem consequence (p : Purpose) :
    ((words.drop 35).take 4 = ["כאן", "בגדולה", "כאן", "בקטנה"]) ∧
    ((forRoof true p ≠ forRoof false p ↔ p = .openUse) ∧ (susceptible false p = false ↔ p = .roof)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TheUnassignedMatAndItsSize
