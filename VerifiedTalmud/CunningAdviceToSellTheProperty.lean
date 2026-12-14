import VerifiedTalmud.Catalog
/-! 174b:12–13. The first flag marks advice to sell property left with a successor named, the second that it benefits one’s son or a Torah scholar. Rabban Shimon ben Gamliel, whose ruling permits the sale, is taken as the Tanna rabban-shimon-b-gamliel-(ii). The beneficiary was the man’s son and a Torah scholar, and for them the advice is not wicked. -/
namespace Talmud.CunningAdviceToSellTheProperty
open Catalog

def paragraph12 : List String := ["ומי", "אמר", "אביי", "הכי", "והא", "אמר", "אביי", "איזהו", "רשע", "ערום", "זה", "המשיא", "עצה", "למכור", "בנכסי'", "כרשב\"ג"]
def paragraph13 : List String := ["בנו", "שאני", "וצורבא", "מרבנן", "שאני"]

def words : List String := paragraph12 ++ paragraph13
abbrev cunningWicked (advisesSale forSonOrScholar : Bool) : Bool := advisesSale && !forSonOrScholar

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 2).take 1 = ["אביי"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 15).take 1 = ["כרשב\"ג"]) else
  false

theorem textualCase  :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 10).take 4 = ["זה", "המשיא", "עצה", "למכור"]) ∧
    (cunningWicked true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «abaye» = true ∧
     inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     (words.drop 16).take 5 = ["בנו", "שאני", "וצורבא", "מרבנן", "שאני"]) ∧
    (cunningWicked a true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CunningAdviceToSellTheProperty
