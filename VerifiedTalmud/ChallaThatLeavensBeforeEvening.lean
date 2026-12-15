import VerifiedTalmud.Catalog
/-! 46b:1. The first flag marks dough that belongs to its owner, the second that it is consecrated. The separated challa is consecrated, so “it shall not be seen” does not apply to it. The first flag marks that the challa leavened, the second that she set it aside until evening as instructed. Set aside, its leavening is no fault. -/
namespace Talmud.ChallaThatLeavensBeforeEvening
open Catalog

def words : List String := ["לא", "זה", "הוא", "חמץ", "שמוזהרין", "עליו", "בבל", "יראה", "ובבל", "ימצא", "אלא", "מפרישתה", "ומניחתה", "עד", "הערב", "ואם", "החמיצה", "החמיצה:"]

abbrev underBalYeraeh (ownDough consecrated : Bool) : Bool := ownDough && !consecrated
abbrev fault (leavened setAside : Bool) : Bool := leavened && !setAside

theorem textualCase (o : Bool) :
    ((words.drop 0).take 6 = ["לא", "זה", "הוא", "חמץ", "שמוזהרין", "עליו"]) ∧
    (underBalYeraeh o true = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (l : Bool) :
    ((words.drop 12).take 5 = ["ומניחתה", "עד", "הערב", "ואם", "החמיצה"]) ∧
    (fault l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.ChallaThatLeavensBeforeEvening
