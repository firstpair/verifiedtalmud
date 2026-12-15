import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 103a:31–32. World 0 is this world, 1 the World-to-Come; the flags mark that they died before him and that the service is in his death. Since their biers went before his, the service in death is in the World-to-Come. The first flag marks that they died first, the second that Rabbi had explained it. He said it so people would not say they had sinned; with his explanation no suspicion remains. -/
namespace Talmud.ServedInLifeAndInDeath
open Catalog

def paragraph31 : List String := ["יוסף", "חפני", "שמעון", "אפרתי", "הם", "שמשוני", "בחיי", "והם", "ישמשוני", "במותי:", "סבור", "מינה", "בהדין", "עלמא", "הוא", "דקאמר", "כיון", "דחזו", "דקדים", "ערסייהו", "לערסיה", "אמרי", "שמע", "מינה", "לההוא", "עלמא", "הוא", "דקאמר"]
def paragraph32 : List String := ["והאי", "דאמר", "הכי", "דלא", "לימרו", "מילתא", "הואי", "להו", "ועד", "האידנא", "נמי", "זכותו", "דרבי", "הוא", "דאהניא", "להו"]

def words : List String := paragraph31 ++ paragraph32
abbrev servesWhere (diedFirst inDeath : Bool) : Nat := if inDeath && diedFirst then 1 else 0
abbrev suspicion (diedFirst explained : Bool) : Bool := diedFirst && !explained

def inPassage (p : Person) : Bool :=
  if p = «yosef-hefni» then decide ((words.drop 0).take 2 = ["יוסף", "חפני"]) else
  if p = «shimon-efrati» then decide ((words.drop 2).take 2 = ["שמעון", "אפרתי"]) else
  if p = «rabi» then decide ((words.drop 40).take 1 = ["דרבי"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «yosef-hefni» = true ∧
     inPassage «shimon-efrati» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 4).take 5 = ["הם", "שמשוני", "בחיי", "והם", "ישמשוני"]) ∧
    (servesWhere true d = (if d then 1 else 0)) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (d : Bool) :
    (inPassage «yosef-hefni» = true ∧
     inPassage «shimon-efrati» = true ∧
     inPassage «rabi» = true ∧
     (words.drop 31).take 5 = ["דלא", "לימרו", "מילתא", "הואי", "להו"]) ∧
    (suspicion d true = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ServedInLifeAndInDeath
