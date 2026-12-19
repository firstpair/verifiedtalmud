import VerifiedTalmud.Catalog
/-! 79b:15. Restrict the habitat choices to settled areas and the indicated woodlands. Inside the land of Israel the distinction changes the ruling. The baraita extends the permission to settled Syria and a fortiori to the other foreign locations. -/
namespace Talmud.FlocksAndSettlementBoundaries
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "אין", "מגדלין", "בהמה", "דקה", "בא\"י", "אבל", "מגדלין", "בחורשין", "שבארץ", "ישראל", "בסוריא", "אפילו", "בישוב", "ואין", "צריך", "לומר", "בחוצה", "לארץ"]

inductive Region where
  | israel | syria | elsewhere
  deriving DecidableEq
def permitted (r : Region) (woodland : Bool) :=
  decide (r ≠ .israel) || woodland

theorem textualCase (woods : Bool) :
    ((words.drop 2).take 5 = ["אין", "מגדלין", "בהמה", "דקה", "בא\"י"] ∧
     (words.drop 7).take 5 = ["אבל", "מגדלין", "בחורשין", "שבארץ", "ישראל"]) ∧
    (permitted .israel woods = true ↔ woods = true) := by
  refine ⟨by decide, ?_⟩
  cases woods <;> decide

theorem consequence (r : Region) :
    ((words.drop 12).take 8 = ["בסוריא", "אפילו", "בישוב", "ואין", "צריך", "לומר", "בחוצה", "לארץ"]) ∧
    (permitted r false = true ↔ r = .syria ∨ r = .elsewhere) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.FlocksAndSettlementBoundaries
