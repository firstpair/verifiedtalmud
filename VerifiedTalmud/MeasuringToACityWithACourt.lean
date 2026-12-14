import VerifiedTalmud.Catalog
/-! 45b:7–9. “If one be found” excludes places where slain bodies are commonly found. The first flag says the place is such, the second that a city with a court is available. They pass it over and measure to a city that has a court of twenty-three, even if it is not the nearest. The first flag says the city is nearest, the second that it has a court. -/
namespace Talmud.MeasuringToACityWithACourt
open Catalog

def paragraph7 : List String := ["נמצא", "סמוך", "לספר", "או", "לעיר", "שרובה", "עובדי", "כוכבים", "כו'", "דכתיב", "כי", "ימצא", "פרט", "למצוי"]
def paragraph8 : List String := ["או", "לעיר", "שאין", "בה", "ב\"ד", "דבעינא", "זקני", "העיר", "וליכא", "אין", "מודדין", "אלא", "לעיר", "כו'", "פשיטא", "כיון", "דתנא", "לעיר", "שאין", "בה", "ב\"ד", "אנא", "ידענא", "דאין", "מודדין", "אלא", "לעיר", "שיש", "בה", "בית", "דין"]
def paragraph9 : List String := ["הא", "קא", "משמע", "לן", "כדתניא", "מנין", "שאם", "נמצא", "סמוך", "לעיר", "שאין", "בה", "ב\"ד", "שמניחין", "אותה", "ומודדין", "לעיר", "שיש", "בה", "בית", "דין", "ת\"ל", "(דברים", "כא,", "ג)", "ולקחו", "זקני", "העיר", "ההיא", "מכל", "מקום"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev measuredTo (nearest hasCourt : Bool) : Bool := hasCourt
abbrev ritePerformed (foundWhereCommon nearCourt : Bool) : Bool := !foundWhereCommon && nearCourt

theorem textualCase (c : Bool) :
    ((words.drop 9).take 5 = ["דכתיב", "כי", "ימצא", "פרט", "למצוי"]) ∧
    (ritePerformed true c = false ∧ ritePerformed false true = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (n : Bool) :
    ((words.drop 58).take 8 = ["שמניחין", "אותה", "ומודדין", "לעיר", "שיש", "בה", "בית", "דין"]) ∧
    (measuredTo true false = false ∧ measuredTo n true = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> decide

end Talmud.MeasuringToACityWithACourt
