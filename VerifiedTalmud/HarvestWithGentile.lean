import VerifiedTalmud.Catalog
/-! 56a:1. The flag says whether gentile. Permitted. -/
namespace Talmud.HarvestWithGentile
open Catalog

def words : List String := ["ואין", "בוצרין", "עם", "ישראל", "שעושה", "פירותיו", "בטומאה", "וכ\"ש", "שאין", "דורכין", "אבל", "בוצרין", "עם", "העובד", "כוכבים", "בגת", "שמותר", "לגרום", "טומאה", "לחולין", "שבא\"י:"]

abbrev permitted5650 (gentile : Bool) : Bool := gentile

theorem textualCase  :
    ((words.drop 0).take 7 = ["ואין", "בוצרין", "עם", "ישראל", "שעושה", "פירותיו", "בטומאה"]) ∧
    (permitted5650 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 10).take 6 = ["אבל", "בוצרין", "עם", "העובד", "כוכבים", "בגת"]) ∧
    (permitted5650 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HarvestWithGentile
