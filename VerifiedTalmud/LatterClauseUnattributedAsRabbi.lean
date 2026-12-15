import VerifiedTalmud.Catalog
/-! 23a:3. On this explanation, the first clause was taught unattributed according to the Rabbis. The number is the clause (1 the first, 2 the latter). The latter clause was taught unattributed according to Rabbi (Yehuda HaNasi). -/
namespace Talmud.LatterClauseUnattributedAsRabbi
open Catalog

def words : List String := ["רישא", "סתם", "לן", "כרבנן", "סיפא", "סתם", "לן", "כרבי"]

abbrev followsUnattributed (clause : Nat) (rabbis rabbi : String) : String := if clause = 1 then rabbis else rabbi

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 7).take 1 = ["כרבי"]) else
  false

theorem textualCase  :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 4 = ["רישא", "סתם", "לן", "כרבנן"]) ∧
    (followsUnattributed 1 "Rabbis" "Rabbi" = "Rabbis") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabi» = true ∧
     (words.drop 4).take 4 = ["סיפא", "סתם", "לן", "כרבי"]) ∧
    (followsUnattributed 2 "Rabbis" "Rabbi" = "Rabbi") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LatterClauseUnattributedAsRabbi
