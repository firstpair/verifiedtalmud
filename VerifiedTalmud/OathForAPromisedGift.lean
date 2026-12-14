import VerifiedTalmud.Catalog
/-! 35a:2–3. The first flag marks a claim of money owed, as with a deposit; the second, that the witnesses knew the testimony before the oath was imposed. A promise to give is not a monetary claim. The oath was imposed for testimony they might know in the future, so it preceded the testimony. -/
namespace Talmud.OathForAPromisedGift
open Catalog

def paragraph2 : List String := ["מתני׳", "משביע", "אני", "עליכם", "אם", "לא", "תבואו", "ותעידוני", "שאמר", "איש", "פלוני", "ליתן", "לי", "מאתים", "זוז", "ולא", "נתן", "הרי", "אלו", "פטורים", "שאין", "חייבין", "אלא", "על", "תביעת", "ממון", "כפקדון"]
def paragraph3 : List String := ["משביע", "אני", "עליכם", "כשתדעו", "לי", "עדות", "שתבואו", "ותעידוני", "הרי", "אלו", "פטורים", "מפני", "שקדמה", "שבועה", "לעדות"]

def words : List String := paragraph2 ++ paragraph3
abbrev liable (monetaryClaim testimonyFirst : Bool) := monetaryClaim && testimonyFirst

theorem textualCase (t : Bool) :
    ((words.drop 20).take 7 = ["שאין", "חייבין", "אלא", "על", "תביעת", "ממון", "כפקדון"]) ∧
    (liable false t = false ∧ liable true true = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (m : Bool) :
    ((words.drop 38).take 4 = ["מפני", "שקדמה", "שבועה", "לעדות"]) ∧
    (liable m false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.OathForAPromisedGift
