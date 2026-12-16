import VerifiedTalmud.Catalog
/-! 5a:1. This continues the account on 4b of the woman taken by mistake. The agent describes a burn and a turn in her fortune. The final first-person verb records the agent bringing her. The sequence belongs to the narrative. -/
namespace Talmud.TheAgentsAccountAtTheOven
open Catalog

def words : List String := ["ומחריא", "תנורא", "שקלתא", "ואנחתא", "אגבה", "דכרעה", "קדחא", "ואיתרע", "מזלה", "ואייתיתה"]

abbrev sequence562 := words.drop 6

theorem textualCase  :
    ((words.drop 6).take 3 = ["קדחא", "ואיתרע", "מזלה"]) ∧
    (sequence562.take 3 = ["קדחא", "ואיתרע", "מזלה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 3 = ["ואיתרע", "מזלה", "ואייתיתה"]) ∧
    (sequence562.drop 3 = ["ואייתיתה"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheAgentsAccountAtTheOven
