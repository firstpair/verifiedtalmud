import VerifiedTalmud.Catalog
/-! 6a:4. The question assumes that their death ends ownership of the sin offering. The second variable represents continuity of the owner despite individual deaths. Holding the deaths fixed, the objection turns on whether the owner persists. The next paragraph addresses precisely that issue. -/
namespace Talmud.DeathOfTheOriginalOfferers
open Catalog

def words : List String := ["והא", "מייתי", "להו", "הנהו", "דחטאו"]

abbrev objection421 (dead continued : Bool) := dead && !continued

theorem textualCase (d : Bool) :
    ((words.drop 0).take 5 = ["והא", "מייתי", "להו", "הנהו", "דחטאו"]) ∧
    (objection421 d false = true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (c : Bool) :
    ((words.drop 0).take 5 = ["והא", "מייתי", "להו", "הנהו", "דחטאו"]) ∧
    (objection421 true c = false ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DeathOfTheOriginalOfferers
