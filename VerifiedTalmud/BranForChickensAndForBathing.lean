import VerifiedTalmud.Catalog
/-! 39b:12. For the chicken feed compare scalding with soaking. For the cleanser compare dry rubbing with soaking. Each flag specifies the choice in its own setting. The explanation about leavening follows the joint description of chewing wheat and placing it on a wound. -/
namespace Talmud.BranForChickensAndForBathing
open Catalog

def words : List String := ["מתני׳", "אין", "שורין", "את", "המורסן", "לתרנגולים", "אבל", "חולטין", "האשה", "לא", "תשרה", "את", "המורסן", "שתוליך", "בידה", "למרחץ", "אבל", "שפה", "היא", "בבשרה", "יבש", "לא", "ילעוס", "אדם", "חיטין", "ויניח", "על", "מכתו", "מפני", "שהן", "מחמיצות:"]

abbrev bran1697 (feed scald dry : Bool) := if feed then scald else dry

theorem textualCase (s d : Bool) :
    ((words.drop 1).take 7 = ["אין", "שורין", "את", "המורסן", "לתרנגולים", "אבל", "חולטין"] ∧
     (words.drop 16).take 5 = ["אבל", "שפה", "היא", "בבשרה", "יבש"]) ∧
    (bran1697 true s d = bran1697 false s d ↔ s = d) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence  :
    ((words.drop 21).take 10 = ["לא", "ילעוס", "אדם", "חיטין", "ויניח", "על", "מכתו", "מפני", "שהן", "מחמיצות:"]) ∧
    (words.take 21 ++ ["לא","ילעוס","אדם","חיטין","ויניח","על","מכתו","מפני","שהן","מחמיצות:"] = words) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BranForChickensAndForBathing
