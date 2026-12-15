import VerifiedTalmud.Catalog
/-! 20b:9–10. The first flag marks a mitzva of the day, the second the time of performance. These are daytime mitzvot, valid at any hour of the day and not at night. A mitzva of the day is valid all day; a mitzva of the night, such as reaping the omer, is valid all night. -/
namespace Talmud.TheWholeDayAndTheWholeNight
open Catalog

def paragraph9 : List String := ["ולהשקיית", "סוטה", "ולעריפת", "העגלה", "ולטהרת", "המצורע"]
def paragraph10 : List String := ["כל", "הלילה", "כשר", "לקצירת", "העומר", "ולהקטר", "חלבים", "ואברים", "זה", "הכלל", "דבר", "שמצותו", "ביום", "כשר", "כל", "היום", "דבר", "שמצותו", "בלילה", "כשר", "כל", "הלילה:"]

def words : List String := paragraph9 ++ paragraph10
abbrev validTime (dayMitzva duringDay : Bool) : Bool := dayMitzva == duringDay

theorem textualCase  :
    ((words.drop 0).take 6 = ["ולהשקיית", "סוטה", "ולעריפת", "העגלה", "ולטהרת", "המצורע"]) ∧
    (validTime true true = true ∧ validTime true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 8 = ["זה", "הכלל", "דבר", "שמצותו", "ביום", "כשר", "כל", "היום"]) ∧
    (validTime false false = true ∧ validTime false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheWholeDayAndTheWholeNight
