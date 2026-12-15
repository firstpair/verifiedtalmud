import VerifiedTalmud.Catalog
/-! 73b:12–14. First flag (exemptFromDeath): the initial stage has occurred; for the fine: second flag, the act was completed. From the initial stage he is exempt from being killed to save her; the money is due only at completion. First flag: he first degraded her in an atypical act; second: he then completed a typical act. Only then is he no longer to be killed and yet pays the fine. -/
namespace Talmud.DegradedFromTheInitialStage
open Catalog

def paragraph12 : List String := ["אמרוה", "רבנן", "קמיה", "דרב", "חסדא", "משעת", "העראה", "דפגמה", "איפטר", "לה", "מקטלא", "ממונא", "לא", "משלם", "עד", "גמר", "ביאה"]
def paragraph13 : List String := ["הניחא", "למאן", "דאמר", "העראה", "זו", "נשיקה", "אלא", "למ\"ד", "העראה", "זו", "הכנסת", "עטרה", "מאי", "איכא", "למימר"]
def paragraph14 : List String := ["אלא", "אמר", "רב", "חסדא", "כגון", "שבא", "עליה", "שלא", "כדרכה", "וחזר", "ובא", "עליה", "כדרכה"]

def words : List String := paragraph12 ++ paragraph13 ++ paragraph14
abbrev exemptFromDeath (initialStage : Bool) : Bool := initialStage
abbrev paysFine (degradedEarlier completedTypical : Bool) : Bool := degradedEarlier && completedTypical

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 34).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase  :
    (inPassage «rav-chisda» = true ∧
     (words.drop 5).take 12 = ["משעת", "העראה", "דפגמה", "איפטר", "לה", "מקטלא", "ממונא", "לא", "משלם", "עד", "גמר", "ביאה"]) ∧
    (exemptFromDeath true = true ∧ paysFine true true = true ∧ paysFine true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 36).take 9 = ["כגון", "שבא", "עליה", "שלא", "כדרכה", "וחזר", "ובא", "עליה", "כדרכה"]) ∧
    (paysFine true true = true ∧ paysFine false c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.DegradedFromTheInitialStage
