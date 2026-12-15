import VerifiedTalmud.Catalog
/-! 23a:17–18. The flag marks sacrificial food, the number the severity of the added prohibition (2 for Yom Kippur). Although Yom Kippur is severe, it does not take effect on the already forbidden carcass, so severity alone does not explain Rabbi Shimon’s view. Only with sacrificial food did the Merciful One reveal that a prohibition takes effect where another already exists, even a lesser one. -/
namespace Talmud.ProhibitionUponProhibitionInSacredFood
open Catalog

def paragraph17 : List String := ["וכי", "תימא", "סבירא", "ליה", "לר\"ש", "דנותר", "איסור", "חמור", "הוא", "וחייל", "על", "איסור", "קל", "דעולין", "והא", "נבלה", "דאיסור", "קל", "הוא", "ויום", "הכיפורים", "דאיסור", "חמור", "הוא", "ולא", "קאתי", "איסור", "יום", "כיפורים", "דחמור", "וחייל", "על", "נבלה", "דקל", "הוא"]
def paragraph18 : List String := ["אלא", "בקדשים", "גלי", "רחמנא", "דאתי", "איסור", "חל", "על", "איסור"]

def words : List String := paragraph17 ++ paragraph18
abbrev appliesOnTop (sacredFood : Bool) (severity : Nat) : Bool := sacredFood && decide (0 < severity)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 4).take 1 = ["לר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 24).take 9 = ["ולא", "קאתי", "איסור", "יום", "כיפורים", "דחמור", "וחייל", "על", "נבלה"]) ∧
    (appliesOnTop false 2 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 36).take 8 = ["בקדשים", "גלי", "רחמנא", "דאתי", "איסור", "חל", "על", "איסור"]) ∧
    (appliesOnTop true 1 = true ∧ appliesOnTop true 2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ProhibitionUponProhibitionInSacredFood
