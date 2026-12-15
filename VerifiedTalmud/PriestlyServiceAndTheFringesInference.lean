import VerifiedTalmud.Catalog
/-! 43a:17–18. The rejected inference treats permission for mixed fabrics during service as enough to distinguish the class. Both service and nonservice would have to allow the mixture for a blanket exemption. -/
namespace Talmud.PriestlyServiceAndTheFringesInference
open Catalog

def paragraph17 : List String := ["כהנים", "איצטריכא", "ליה", "ס\"ד", "אמינא", "הואיל", "וכתיב", "(דברים", "כב,", "יא)", "לא", "תלבש", "שעטנז", "צמר", "ופשתים", "יחדיו", "גדילים", "תעשה", "לך", "מאן", "דלא", "אישתרי", "כלאים", "לגביה", "בלבישה", "הוא", "דמיחייב", "בציצית", "הני", "כהנים", "הואיל", "ואישתרי", "כלאים", "לגבייהו", "לא", "ליחייבו"]
def paragraph18 : List String := ["קמ\"ל", "נהי", "דאישתרי", "בעידן", "עבודה", "בלא", "עידן", "עבודה", "לא", "אישתרי"]

def words : List String := paragraph17 ++ paragraph18
abbrev exceptionApplies (priest serving : Bool) := priest && serving
abbrev blanket (priest : Bool) := exceptionApplies priest true && exceptionApplies priest false

theorem textualCase  :
    ((words.drop 19).take 9 = ["מאן", "דלא", "אישתרי", "כלאים", "לגביה", "בלבישה", "הוא", "דמיחייב", "בציצית"] ∧
     (words.drop 28).take 8 = ["הני", "כהנים", "הואיל", "ואישתרי", "כלאים", "לגבייהו", "לא", "ליחייבו"]) ∧
    (exceptionApplies true true ≠ exceptionApplies false true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 37).take 9 = ["נהי", "דאישתרי", "בעידן", "עבודה", "בלא", "עידן", "עבודה", "לא", "אישתרי"]) ∧
    (blanket p = false ∧ exceptionApplies p false = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PriestlyServiceAndTheFringesInference
