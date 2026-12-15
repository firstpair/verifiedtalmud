import VerifiedTalmud.Catalog
/-! 31b:10–11. The first flag says the father sent him, the second that the errand is also his own need. Sent by his father, he does not say he comes for himself, but for Father. The first flag says it is within twelve months of the death, the second that the father has died. After twelve months he says “of blessed memory for the World-to-Come”. -/
namespace Talmud.HonoringAFatherInLifeAndDeath
open Catalog

def paragraph10 : List String := ["ת\"ר", "מכבדו", "בחייו", "ומכבדו", "במותו", "בחייו", "כיצד", "הנשמע", "בדבר", "אביו", "למקום", "לא", "יאמר", "שלחוני", "בשביל", "עצמי", "מהרוני", "בשביל", "עצמי", "פטרוני", "בשביל", "עצמי", "אלא", "כולהו", "בשביל", "אבא"]
def paragraph11 : List String := ["במותו", "כיצד", "היה", "אומר", "דבר", "שמועה", "מפיו", "לא", "יאמר", "כך", "אמר", "אבא", "אלא", "כך", "אמר", "אבא", "מרי", "הריני", "כפרת", "משכבו", "והני", "מילי", "תוך", "שנים", "עשר", "חדש", "מכאן", "ואילך", "אומר", "זכרונו", "לברכה", "לחיי", "העולם", "הבא"]

def words : List String := paragraph10 ++ paragraph11
abbrev mayMentionSelf (fatherSent ownNeed : Bool) : Bool := !fatherSent && ownNeed
abbrev saysAtonement (withinYear deceased : Bool) : Bool := deceased && withinYear

theorem textualCase (o : Bool) :
    ((words.drop 11).take 5 = ["לא", "יאמר", "שלחוני", "בשביל", "עצמי"]) ∧
    (mayMentionSelf true o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (w : Bool) :
    ((words.drop 46).take 14 = ["והני", "מילי", "תוך", "שנים", "עשר", "חדש", "מכאן", "ואילך", "אומר", "זכרונו", "לברכה", "לחיי", "העולם", "הבא"]) ∧
    (saysAtonement w true = w) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.HonoringAFatherInLifeAndDeath
