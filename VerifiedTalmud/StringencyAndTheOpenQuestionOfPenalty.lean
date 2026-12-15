import VerifiedTalmud.Catalog
/-! 20a:7. The stated restriction concerns opening dissolution on regret alone. Hold the separate penalty question open. The two possibilities agree about regret and differ on whether an additional sanction occurs. -/
namespace Talmud.StringencyAndTheOpenQuestionOfPenalty
open Catalog

def words : List String := ["בשלמא", "מחמירין", "דלא", "פתחינן", "ליה", "בחרטה", "אלא", "עונשין", "היכי", "דמי"]

abbrev compatible61 (regretAlone penalty : Bool) := regretAlone = false ∧ (penalty = true ∨ penalty = false)
abbrev observation61 (penalty : Bool) := (false,penalty)

theorem textualCase (r p : Bool) :
    ((words.drop 0).take 6 = ["בשלמא", "מחמירין", "דלא", "פתחינן", "ליה", "בחרטה"]) ∧
    (compatible61 r p ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases p <;> decide

theorem consequence  :
    ((words.drop 6).take 4 = ["אלא", "עונשין", "היכי", "דמי"]) ∧
    ((observation61 true).1 = (observation61 false).1 ∧ compatible61 false true ∧ compatible61 false false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StringencyAndTheOpenQuestionOfPenalty
