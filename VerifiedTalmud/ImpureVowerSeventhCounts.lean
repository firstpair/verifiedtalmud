import VerifiedTalmud.Catalog
/-! 17a:1–2. Leaves, enters. The flag says whether he vowed while impure. -/
namespace Talmud.ImpureVowerSeventhCounts
open Catalog

def paragraph1 : List String := ["הכא", "במאי", "עסקינן", "ביוצא", "ונכנס"]
def paragraph2 : List String := ["איתיביה", "אין", "בין", "טמא", "שנזר", "לנזיר", "טהור", "שנטמא", "אלא", "טמא", "שנזר", "שביעי", "שלו", "עולה", "לו", "למנין", "ונזיר", "טהור", "שנטמא", "אין", "שביעי", "שלו", "עולה", "לו", "למנין", "ואי", "ס\"ד", "לא", "חיילא", "אמאי", "עולה", "לו", "מן", "המנין"]

def words : List String := paragraph1 ++ paragraph2
abbrev counts5557 (impureVower : Bool) : Bool := impureVower

theorem textualCase  :
    ((words.drop 3).take 2 = ["ביוצא", "ונכנס"]) ∧
    (counts5557 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 7 = ["טמא", "שנזר", "שביעי", "שלו", "עולה", "לו", "למנין"]) ∧
    (counts5557 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImpureVowerSeventhCounts
