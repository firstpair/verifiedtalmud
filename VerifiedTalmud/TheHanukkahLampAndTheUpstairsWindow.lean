import VerifiedTalmud.Catalog
/-! 21b:8. Distinguish the outside doorway from the upper window facing the public thoroughfare. Select the stated sufficient alternative during danger. The function records this option without making it mandatory. -/
namespace Talmud.TheHanukkahLampAndTheUpstairsWindow
open Catalog

def words : List String := ["ת\"ר", "נר", "חנוכה", "מצוה", "להניחה", "על", "פתח", "ביתו", "מבחוץ", "אם", "היה", "דר", "בעלייה", "מניחה", "בחלון", "הסמוכה", "לרה\"ר", "ובשעת", "הסכנה", "מניחה", "על", "שלחנו", "ודיו"]

abbrev site238 (upstairs danger : Bool) := if danger then "table" else if upstairs then "window" else "doorway"

theorem textualCase (u : Bool) :
    ((words.drop 5).take 4 = ["על", "פתח", "ביתו", "מבחוץ"] ∧
     (words.drop 12).take 5 = ["בעלייה", "מניחה", "בחלון", "הסמוכה", "לרה\"ר"]) ∧
    ((site238 u false = "window" ↔ u = true) ∧ (site238 u false = "doorway" ↔ u = false)) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (u d : Bool) :
    ((words.drop 17).take 6 = ["ובשעת", "הסכנה", "מניחה", "על", "שלחנו", "ודיו"]) ∧
    (site238 u d = "table" ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> cases d <;> decide

end Talmud.TheHanukkahLampAndTheUpstairsWindow
