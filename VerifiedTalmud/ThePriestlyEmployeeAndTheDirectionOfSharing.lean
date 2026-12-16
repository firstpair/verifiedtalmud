import VerifiedTalmud.Catalog
/-! 57b:13. From the household’s perspective the concern requires receiving some of the employee’s food. The reply treats supplying his food as defeating that concern. In this argument, providing food to the priest removes the presumption of sharing his teruma. The model concerns the presumption in this example. -/
namespace Talmud.ThePriestlyEmployeeAndTheDirectionOfSharing
open Catalog

def words : List String := ["אלא", "מעתה", "לקיט", "כהן", "לישראל", "לא", "ליכול", "בתרומה", "דלמא", "אתו", "למיכל", "בהדיה", "השתא", "מדידהו", "ספו", "ליה", "מדידיה", "אכלי"]

abbrev risk172 (supplies receives : Bool) := receives && !supplies

theorem textualCase (s r : Bool) :
    ((words.drop 2).take 10 = ["לקיט", "כהן", "לישראל", "לא", "ליכול", "בתרומה", "דלמא", "אתו", "למיכל", "בהדיה"]) ∧
    (risk172 s r = true → r = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases r <;> decide

theorem consequence (r : Bool) :
    ((words.drop 12).take 6 = ["השתא", "מדידהו", "ספו", "ליה", "מדידיה", "אכלי"]) ∧
    (risk172 true r = false ∧ risk172 false r = r) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.ThePriestlyEmployeeAndTheDirectionOfSharing
