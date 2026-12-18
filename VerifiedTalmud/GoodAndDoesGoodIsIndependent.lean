import VerifiedTalmud.Catalog
/-! 46b:1. The flag says whether it opens with “Blessed”. It is independent. -/
namespace Talmud.GoodAndDoesGoodIsIndependent
open Catalog

def words : List String := ["ויש", "מהן", "שחותם", "בהן", "בברוך", "ואין", "פותח", "בברוך", "והטוב", "והמטיב", "פותח", "בברוך", "ואין", "חותם", "בברוך", "מכלל", "דברכה", "בפני", "עצמה", "היא"]

abbrev independent3077 (opensWithBlessed : Bool) : Bool := opensWithBlessed

theorem textualCase  :
    ((words.drop 8).take 7 = ["והטוב", "והמטיב", "פותח", "בברוך", "ואין", "חותם", "בברוך"]) ∧
    (independent3077 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 15).take 5 = ["מכלל", "דברכה", "בפני", "עצמה", "היא"]) ∧
    (independent3077 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.GoodAndDoesGoodIsIndependent
