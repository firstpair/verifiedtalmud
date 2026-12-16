import VerifiedTalmud.Catalog
/-! 62a:22. The narrative gives the opening disclaimer twice following the sequence described in the question. The last clauses share a term for sorcery and distinguish the two agents. -/
namespace Talmud.StandingAndTheRepeatedDisclaimer
open Catalog

def words : List String := ["ואי", "אנשי", "ויתיב", "ואח\"כ", "משמש", "מאי", "תקנתיה", "כי", "קאי", "לימא", "הכי", "לא", "לי", "לא", "לי", "לא", "תחים", "ולא", "תחתים", "לא", "הני", "ולא", "מהני", "לא", "חרשי", "דחרשא", "ולא", "חרשי", "דחרשתא"]

abbrev opening559 := (words.drop 11).take 4
abbrev closing559 := words.reverse.take 6

theorem textualCase  :
    ((words.drop 7).take 8 = ["כי", "קאי", "לימא", "הכי", "לא", "לי", "לא", "לי"]) ∧
    (opening559 = ["לא", "לי", "לא", "לי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 23).take 6 = ["לא", "חרשי", "דחרשא", "ולא", "חרשי", "דחרשתא"]) ∧
    (closing559.reverse = ["לא", "חרשי", "דחרשא", "ולא", "חרשי", "דחרשתא"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.StandingAndTheRepeatedDisclaimer
