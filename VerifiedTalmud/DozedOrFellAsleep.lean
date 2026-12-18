import VerifiedTalmud.Catalog
/-! 120b:1. The flag says whether they fell fast asleep. They may not eat. -/
namespace Talmud.DozedOrFellAsleep
open Catalog

def words : List String := ["ר'", "יוסי", "אומר", "נתנמנמו", "יאכלו", "נרדמו", "לא", "יאכלו", "הפסח", "אחר", "חצות", "מטמא", "את", "הידים", "הפגול", "והנותר", "מטמאין", "את", "הידים:"]

abbrev mayEat3031 (deepSleep : Bool) : Bool := !deepSleep

theorem textualCase  :
    ((words.drop 0).take 5 = ["ר'", "יוסי", "אומר", "נתנמנמו", "יאכלו"]) ∧
    (mayEat3031 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 5).take 3 = ["נרדמו", "לא", "יאכלו"]) ∧
    (mayEat3031 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.DozedOrFellAsleep
