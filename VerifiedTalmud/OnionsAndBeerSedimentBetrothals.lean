import VerifiedTalmud.Catalog
/-! 52b:3–4. The flags mark a mere handful and that the owner relinquished it. A handful taken without permission is stolen and does not betroth; a bundle would be different. The flags mark a case of teruma and a case of betrothal. Rava says that rule was said for teruma only. -/
namespace Talmud.OnionsAndBeerSedimentBetrothals
open Catalog

def paragraph3 : List String := ["ההוא", "אריסא", "דקדיש", "במוזא", "דשמכי", "אתא", "לקמיה", "דרבא", "אמר", "ליה", "מאן", "אחלך", "והני", "מילי", "במוזא", "אבל", "כישא", "מצי", "אמר", "ליה", "אנא", "שקלי", "כישא", "שקיל", "את", "כישא", "כישא", "כי", "כישא"]
def paragraph4 : List String := ["ההוא", "סרסיא", "דקדיש", "בפרומא", "דשיכרא", "אתא", "מריה", "דשיכרא", "אשכחיה", "אמר", "ליה", "אמאי", "לא", "תיתיב", "מהאי", "חריפא", "אתא", "לקמיה", "דרבא", "אמר", "לא", "אמרו", "כלך", "אצל", "יפות", "אלא", "לענין", "תרומה", "בלבד"]

def words : List String := paragraph3 ++ paragraph4
abbrev betrothed (handful ownerRelinquished : Bool) : Bool := !handful || ownerRelinquished
abbrev choiceRuleApplies (teruma : Bool) (betrothal : Bool) : Bool := teruma && !betrothal

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 7).take 1 = ["דרבא"]) else
  false

theorem textualCase (h r : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 5 = ["מאן", "אחלך", "והני", "מילי", "במוזא"]) ∧
    (betrothed h r = false ↔ h = true ∧ r = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases r <;> decide

theorem consequence (t b : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 49).take 9 = ["לא", "אמרו", "כלך", "אצל", "יפות", "אלא", "לענין", "תרומה", "בלבד"]) ∧
    (choiceRuleApplies t b = true ↔ t = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases b <;> decide

end Talmud.OnionsAndBeerSedimentBetrothals
