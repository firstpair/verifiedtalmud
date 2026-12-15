import VerifiedTalmud.Catalog
/-! 102b:19–20. The first flag marks a purchase made on condition, the second one made in the exilarch’s name. Without a condition the exilarch may refuse both honor and disgrace. On Abaye’s reading, one who buys a field in the exilarch’s name on condition can compel him to sell it over. -/
namespace Talmud.ExilarchNameFieldPurchase
open Catalog

def paragraph19 : List String := ["אלא", "אימא", "סיפא", "על", "מנת", "כופין", "אותו", "ריש", "גלותא", "למכור", "אמאי", "ולימא", "ריש", "גלותא", "לא", "יקרייכו", "בעינא", "ולא", "זילותייכו", "בעינא"]
def paragraph20 : List String := ["אלא", "אמר", "אביי", "ה\"ק", "הלוקח", "שדה", "בשם", "חבירו", "(ריש", "גלותא)"]

def words : List String := paragraph19 ++ paragraph20
abbrev exilarchCompelled (onCondition inHisName : Bool) : Bool := onCondition && inHisName

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 21).take 2 = ["אמר", "אביי"]) else
  false

theorem textualCase (n : Bool) :
    (inPassage «abaye» = true ∧
     (words.drop 11).take 6 = ["ולימא", "ריש", "גלותא", "לא", "יקרייכו", "בעינא"]) ∧
    (exilarchCompelled false n = false) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

theorem consequence  :
    (inPassage «abaye» = true ∧
     (words.drop 24).take 4 = ["הלוקח", "שדה", "בשם", "חבירו"]) ∧
    (exilarchCompelled true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ExilarchNameFieldPurchase
