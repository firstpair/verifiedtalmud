import VerifiedTalmud.Catalog
/-! 48a:10. Even if he said only “they are before you, let father come and eat”, the gift is forbidden. The first flag is that he said the gift was only so that father comes; the second that the meal itself shows the purpose. Because the meal proves what the gift is for; without that evidence only an explicit statement would forbid it. -/
namespace Talmud.FatherComesToEatAtTheMeal
open Catalog

def words : List String := ["לישנא", "אחרינא", "אמרין", "לה", "אמר", "רבא", "לא", "תימא", "טעמא", "דא\"ל", "והינן", "לפניך", "הוא", "דאסור", "אבל", "א\"ל", "הן", "לפניך", "שיבא", "אבא", "ויאכל", "מותר", "אלא", "אפילו", "אמר", "ליה", "הן", "לפניך", "יבא", "אבא", "ויאכל", "אסור", "מאי", "טעמא", "סעודתו", "מוכחת", "עליו"]

abbrev forbiddenGift (saidOnlySo mealShowsIt : Bool) := saidOnlySo || mealShowsIt

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 4).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 10 = ["אלא", "אפילו", "אמר", "ליה", "הן", "לפניך", "יבא", "אבא", "ויאכל", "אסור"]) ∧
    (forbiddenGift false true = true ∧ forbiddenGift true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence (s : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 32).take 5 = ["מאי", "טעמא", "סעודתו", "מוכחת", "עליו"]) ∧
    (forbiddenGift s false = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.FatherComesToEatAtTheMeal
