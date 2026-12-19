import VerifiedTalmud.Catalog
/-! 54a:14. His explanation at 54a:12 fits the baraita’s first and last clauses. Only the intervening description of the two forelegs and two hind legs goes beyond his description. -/
namespace Talmud.MiddleClauseOfCamelBinding
open Catalog

def words : List String := ["ואכתי", "לא", "דמי", "בשלמא", "רישא", "וסיפא", "ניחא", "מציעתא", "קשיא"]

def context54ap12 : List String := ["לא", "עקוד", "ולא", "רגול:", "א\"ר", "יהודה", "עקוד", "עקידת", "יד", "ורגל", "כיצחק", "בן", "אברהם", "רגול", "שלא", "יכוף", "ידו", "על", "גבי", "זרועו", "ויקשור"]
inductive Clause where
  | first | middle | last
  deriving DecidableEq
def agrees : Clause → Bool
  | .middle => false
  | _ => true
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context54ap12.drop 4).take 2 = ["א\"ר", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 3).take 4 = ["בשלמא", "רישא", "וסיפא", "ניחא"]) ∧
    (agrees .first = true ∧ agrees .last = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Clause) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 7).take 2 = ["מציעתא", "קשיא"]) ∧
    (agrees c = false ↔ c = .middle) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.MiddleClauseOfCamelBinding
