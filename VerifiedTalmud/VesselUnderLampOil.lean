import VerifiedTalmud.Catalog
/-! 42b:6. Not. The flag says whether before Sabbath. -/
namespace Talmud.VesselUnderLampOil
open Catalog

def words : List String := ["מתני׳", "אין", "נותנין", "כלי", "תחת", "הנר", "לקבל", "בו", "את", "השמן", "ואם", "נתנוה", "מבעוד", "יום", "מותר", "ואין", "ניאותין", "ממנו", "לפי", "שאינו", "מן", "המוכן:"]

abbrev permitted5377 (beforeSabbath : Bool) : Bool := beforeSabbath

theorem textualCase  :
    ((words.drop 1).take 9 = ["אין", "נותנין", "כלי", "תחת", "הנר", "לקבל", "בו", "את", "השמן"]) ∧
    (permitted5377 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 5 = ["ואם", "נתנוה", "מבעוד", "יום", "מותר"]) ∧
    (permitted5377 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VesselUnderLampOil
