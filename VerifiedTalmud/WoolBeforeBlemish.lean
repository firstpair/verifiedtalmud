import VerifiedTalmud.Catalog
/-! 25b:18. The cited baraita forbids wool plucked while the firstborn was sound. Restrict to subsequent lawful slaughter with a blemish present. The inference assumes physical soundness at plucking controls the ban. The answer on 26a challenges that reading. -/
namespace Talmud.WoolBeforeBlemish
open Catalog

def words : List String := ["מיתיבי", "התולש", "צמר", "מבכור", "תם", "אע\"פ", "שנולד", "בו", "מום", "ושחטו", "אסור", "טעמא", "דתם"]

abbrev objection534 (soundWhenPlucked _laterBlemished _slaughtered : Bool) := soundWhenPlucked

theorem textualCase  :
    ((words.drop 1).take 10 = ["התולש", "צמר", "מבכור", "תם", "אע\"פ", "שנולד", "בו", "מום", "ושחטו", "אסור"]) ∧
    (objection534 true true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    ((words.drop 11).take 2 = ["טעמא", "דתם"]) ∧
    (objection534 s true true = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.WoolBeforeBlemish
