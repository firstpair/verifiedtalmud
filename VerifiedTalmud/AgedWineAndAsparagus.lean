import VerifiedTalmud.Catalog
/-! 51a:7–8. The flag marks aged wine. A true flag marks the act of receiving the cup. The model covers this one item of the six. -/
namespace Talmud.AgedWineAndAsparagus
open Catalog

def paragraph7 : List String := ["כי", "תניא", "ההיא", "במיושן", "כדתנן", "קונם", "יין", "שאני", "טועם", "שהיין", "קשה", "לבני", "מעים", "אמרו", "לו", "והלא", "מיושן", "יפה", "הוא", "לבני", "מעים", "ושתק", "אסור", "בחדש", "ומותר", "במיושן", "שמע", "מינה:"]
def paragraph8 : List String := ["תנו", "רבנן", "ששה", "דברים", "נאמרו", "באספרגוס", "אין", "שותין", "אותו", "אלא", "כשהוא", "חי", "ומלא", "מקבלו", "בימין", "ושותהו", "בשמאל", "ואין", "משיחין", "אחריו", "ואין", "מפסיקין", "בו", "ואין", "מחזירין", "אותו", "אלא", "למי", "שנתנו", "לו", "ורק", "אחריו", "ואין", "סומכין", "אותו", "אלא", "במינו"]

def words : List String := paragraph7 ++ paragraph8
abbrev forbidden (aged : Bool) := !aged
abbrev rightHand (receiving : Bool) := receiving

theorem textualCase (a : Bool) :
    ((words.drop 22).take 4 = ["אסור", "בחדש", "ומותר", "במיושן"]) ∧
    (forbidden a = true ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (a b : Bool) :
    ((words.drop 41).take 4 = ["מקבלו", "בימין", "ושותהו", "בשמאל"]) ∧
    (rightHand a ≠ rightHand b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.AgedWineAndAsparagus
