import VerifiedTalmud.Catalog
/-! 59a:3. The two examples combine dress and sitting among the other group. The model recognizes the described combination only. It gives two separate examples, adornment and equipment for war. The two catalog namesakes cannot be distinguished here. -/
namespace Talmud.TheTwoDressReadings
open Catalog

def words : List String := ["אלא", "שלא", "ילבש", "איש", "שמלת", "אשה", "וישב", "בין", "הנשים", "ואשה", "שמלת", "איש", "ותשב", "בין", "האנשים", "רבי", "אליעזר", "בן", "יעקב", "אומר", "מנין", "שלא", "תצא", "אשה", "בכלי", "זיין", "למלחמה", "ת\"ל", "לא", "יהיה", "כלי", "גבר", "על", "אשה", "ולא", "ילבש", "גבר", "שמלת", "אשה", "שלא", "יתקן", "איש", "בתיקוני", "אשה"]

abbrev firstReading (dress joinsGroup : Bool) := dress && joinsGroup
abbrev secondReading (adornment warGear : Bool) := adornment || warGear

theorem textualCase (d g : Bool) :
    ((words.drop 1).take 8 = ["שלא", "ילבש", "איש", "שמלת", "אשה", "וישב", "בין", "הנשים"] ∧
     (words.drop 9).take 6 = ["ואשה", "שמלת", "איש", "ותשב", "בין", "האנשים"]) ∧
    (firstReading d g = true ↔ d = true ∧ g = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases g <;> decide

theorem consequence (a w : Bool) :
    ((words.drop 15).take 5 = ["רבי", "אליעזר", "בן", "יעקב", "אומר"] ∧
     (words.drop 39).take 5 = ["שלא", "יתקן", "איש", "בתיקוני", "אשה"]) ∧
    (secondReading a false = a ∧ secondReading false w = w) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases w <;> decide

end Talmud.TheTwoDressReadings
