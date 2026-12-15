import VerifiedTalmud.Catalog
/-! 74b:10. Naaman asked pardon for bowing in the house of Rimmon; a gentile is not commanded, so even public coercion does not require him to die. The first flag marks being commanded, the second public coercion. Rav Adda bar Ahava is left unnamed, as the catalog cannot tell its two entries apart. “Go in peace”: he did not object, which shows that the gentile asking pardon for bowing is not held to the commandment. -/
namespace Talmud.NaamanBowsInTheHouseOfRimmon
open Catalog

def words : List String := ["מאי", "הוי", "עלה", "אמר", "רב", "אדא", "בר", "אהבה", "אמרי", "בי", "רב", "כתיב", "(מלכים", "ב", "ה,", "יח)", "לדבר", "הזה", "יסלח", "ה'", "לעבדך", "בבא", "אדני", "בית", "רמון", "להשתחות", "שמה", "והוא", "נשען", "על", "ידי", "והשתחויתי", "וכתיב", "(מלכים", "ב", "ה,", "יט)", "ויאמר", "לו", "לך", "לשלום"]

abbrev mustDieRather (commanded publicCoercion : Bool) : Bool := commanded && publicCoercion
abbrev answeredInPeace (gentileAsks pardonForBowing : Bool) : Bool := gentileAsks && pardonForBowing

theorem textualCase (p : Bool) :
    ((words.drop 21).take 6 = ["בבא", "אדני", "בית", "רמון", "להשתחות", "שמה"]) ∧
    (mustDieRather false p = false ∧ mustDieRather true true = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (g : Bool) :
    ((words.drop 37).take 4 = ["ויאמר", "לו", "לך", "לשלום"]) ∧
    (answeredInPeace true true = true ∧ answeredInPeace g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.NaamanBowsInTheHouseOfRimmon
