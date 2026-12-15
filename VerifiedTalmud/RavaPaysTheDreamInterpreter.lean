import VerifiedTalmud.Catalog
/-! 56a:16. The first flag marks payment, the second a dream that is itself a good omen. Once Rava paid him, the interpreter read every dream favorably. He told Rava that Abaye would die and his academy would come to Rava. -/
namespace Talmud.RavaPaysTheDreamInterpreter
open Catalog

def words : List String := ["לסוף", "אתא", "רבא", "ויהיב", "ליה", "אגרא", "א\"ל", "חזאי", "אשיתא", "דנפל", "א\"ל", "נכסים", "בלא", "מצרים", "קנית", "א\"ל", "חזאי", "אפדנא", "דאביי", "דנפל", "וכסיין", "אבקיה", "א\"ל", "אביי", "שכיב", "ומתיבתיה", "אתיא", "לגבך", "א\"ל", "חזאי", "אפדנא", "דידי", "דנפיל", "ואתו", "כולי", "עלמא", "שקיל", "לבינתא", "לבינתא", "א\"ל", "שמעתתך", "מבדרן", "בעלמא", "א\"ל", "חזאי", "דאבקע", "רישי", "ונתר", "מוקרי", "א\"ל", "אודרא", "מבי", "סדיא", "נפיק", "א\"ל", "אקריון", "הללא", "מצראה", "בחלמא", "א\"ל", "ניסא", "מתרחשי", "לך"]

abbrev favorable (paid omen : Bool) : Bool := paid || omen
abbrev academyHead (abayeDied paidInterpreter : Bool) : Person := if abayeDied && paidInterpreter then «rava» else «abaye»

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 23).take 2 = ["אביי", "שכיב"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 6 = ["לסוף", "אתא", "רבא", "ויהיב", "ליה", "אגרא"]) ∧
    (favorable true o = true ∧ favorable false false = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (p : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 23).take 5 = ["אביי", "שכיב", "ומתיבתיה", "אתיא", "לגבך"]) ∧
    (academyHead true true = «rava» ∧ academyHead false p = «abaye») := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.RavaPaysTheDreamInterpreter
