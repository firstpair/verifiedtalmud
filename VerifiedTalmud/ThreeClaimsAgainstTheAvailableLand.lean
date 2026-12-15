import VerifiedTalmud.Catalog
/-! 7b:19–20. Keep intermediate land available and vary the two extremes. Grades increase from inferior to superior. Compare each claimant under the single-grade and full inventories. -/
namespace Talmud.ThreeClaimsAgainstTheAvailableLand
open Catalog

def paragraph19 : List String := ["איתיביה", "אין", "לו", "אלא", "עידית", "כולם", "גובין", "מן", "העידית", "בינונית", "כולם", "גובין", "בינונית", "זיבורית", "כולם", "גובין", "זיבורית"]
def paragraph20 : List String := ["היו", "לו", "עידית", "ובינונית", "וזיבורית", "נזקין", "בעידית", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית", "עידית", "ובינונית", "נזקין", "בעידית", "ב\"ח", "וכתובת", "אשה", "בבינונית", "בינונית", "וזיבורית", "נזקין", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית"]

def words : List String := paragraph19 ++ paragraph20
inductive Claim where | damage | debt | marriage deriving DecidableEq
def grade (high low : Bool) : Claim → Nat
  | .damage => if high then 3 else 2
  | .debt => 2
  | .marriage => if low then 1 else 2

theorem textualCase (h l : Bool) :
    ((words.drop 30).take 8 = ["עידית", "ובינונית", "נזקין", "בעידית", "ב\"ח", "וכתובת", "אשה", "בבינונית"] ∧
     (words.drop 38).take 6 = ["בינונית", "וזיבורית", "נזקין", "ובעל", "חוב", "בבינונית"]) ∧
    ((grade h l .debt = grade h l .damage ∨ grade h l .debt = grade h l .marriage) ↔ h = false ∨ l = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases l <;> decide

theorem consequence (c : Claim) :
    ((words.drop 9).take 4 = ["בינונית", "כולם", "גובין", "בינונית"] ∧
     (words.drop 22).take 8 = ["נזקין", "בעידית", "ובעל", "חוב", "בבינונית", "וכתובת", "אשה", "בזיבורית"]) ∧
    (grade false false c = grade true true c ↔ c = .debt) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ThreeClaimsAgainstTheAvailableLand
