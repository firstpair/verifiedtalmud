import VerifiedTalmud.Catalog
/-! 92a:6–7. The first flag marks a fit sin offering, the second an animal offering. Both those eaten and the inner ones require laundering, by “one law for all sin offerings”. The first flag marks one left overnight (or made impure or taken out), the second one slaughtered outside its time or place. The first kind had a fit moment, the second never did; neither one’s blood requires laundering. -/
namespace Talmud.BloodOfASinOfferingOnAGarment
open Catalog

def paragraph6 : List String := ["מתני׳", "דם", "חטאת", "שנתז", "על", "הבגד", "הרי", "זה", "טעון", "כיבוס", "אע\"פ", "שאין", "הכתוב", "מדבר", "אלא", "בנאכלות", "שנאמר", "(ויקרא", "ו,", "יט)", "במקום", "קדוש", "תאכל", "אחד", "הנאכלות", "ואחד", "הפנימיות", "טעונות", "כיבוס", "שנאמר", "תורת", "החטאת", "תורה", "אחת", "לכל", "החטאות"]
def paragraph7 : List String := ["חטאת", "פסולה", "אין", "דמה", "טעון", "כיבוס", "בין", "שהיתה", "לה", "שעת", "הכושר", "ובין", "שלא", "היתה", "לה", "שעת", "הכושר", "איזו", "היא", "שהיתה", "לה", "שעת", "הכושר", "שלנה", "ושנטמאה", "ושיצאת", "ואיזו", "היא", "שלא", "היתה", "לה", "שעת", "הכושר", "שנשחטה", "חוץ", "לזמנה", "וחוץ", "למקומה", "ושקיבלו", "פסולין", "(וזרקו)", "את", "דמה:"]

def words : List String := paragraph6 ++ paragraph7
abbrev needsLaundering (fitOffering animal : Bool) : Bool := fitOffering && animal
abbrev hadFitMoment (leftOvernight slaughteredOutsideTime : Bool) : Bool := leftOvernight && !slaughteredOutsideTime

theorem textualCase (a : Bool) :
    ((words.drop 23).take 6 = ["אחד", "הנאכלות", "ואחד", "הפנימיות", "טעונות", "כיבוס"]) ∧
    (needsLaundering true a = a ∧ needsLaundering false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (l : Bool) :
    ((words.drop 53).take 7 = ["איזו", "היא", "שהיתה", "לה", "שעת", "הכושר", "שלנה"]) ∧
    (hadFitMoment true false = true ∧ hadFitMoment l true = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BloodOfASinOfferingOnAGarment
