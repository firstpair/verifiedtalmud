import VerifiedTalmud.Catalog
/-! 13a:13–14. The first flag takes Rabbi Shimon’s view, the second marks property consecrated for Temple upkeep. For the Rabbis the verse calls them “the Lord’s offering”, not “an offering to the Lord”, so they are not called an offering in the relevant sense; sacrificial animals are. -/
namespace Talmud.TempleUpkeepCalledAnOffering
open Catalog

def paragraph13 : List String := ["אמר", "רבי", "חנינא", "לא", "קשיא", "הא", "ר\"ש", "הא", "רבנן", "לר\"ש", "איקרי", "קרבן", "לרבנן", "לא", "איקרי", "קרבן"]
def paragraph14 : List String := ["ולא", "והכתיב", "(במדבר", "לא,", "נ)", "ונקרב", "את", "קרבן", "ה'", "קרבן", "ה'", "איקרי", "קרבן", "לה'", "לא", "איקרי"]

def words : List String := paragraph13 ++ paragraph14
abbrev calledOffering (shimonView forTempleUpkeep : Bool) := !forTempleUpkeep || shimonView

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 0).take 3 = ["אמר", "רבי", "חנינא"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 0).take 5 = ["אמר", "רבי", "חנינא", "לא", "קשיא"]) ∧
    (calledOffering s true = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    (inPassage «rabbi-chanina-b-chama» = true ∧
     (words.drop 16).take 2 = ["ולא", "והכתיב"]) ∧
    (calledOffering false true = false ∧ calledOffering false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TempleUpkeepCalledAnOffering
