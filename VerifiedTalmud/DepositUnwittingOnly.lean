import VerifiedTalmud.Catalog
/-! 34b:25. The flag says whether it was unwitting. Likewise. -/
namespace Talmud.DepositUnwittingOnly
open Catalog

def words : List String := ["ותהדר", "עדות", "ותגמר", "לה", "מפקדון", "מזיד", "דלאו", "כשוגג", "מה", "פקדון", "שוגג", "אין", "מזיד", "לא", "אף", "עדות", "שוגג", "אין", "מזיד", "לא", "כי", "היכי", "דיליף", "פקדון", "ממעילה"]

abbrev guilt2868 (unwitting : Bool) : Bool := unwitting

theorem textualCase  :
    ((words.drop 8).take 6 = ["מה", "פקדון", "שוגג", "אין", "מזיד", "לא"]) ∧
    (guilt2868 true = true ∧ guilt2868 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 6 = ["אף", "עדות", "שוגג", "אין", "מזיד", "לא"]) ∧
    (guilt2868 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DepositUnwittingOnly
