import VerifiedTalmud.Catalog
/-! 49b:10. They cursed whoever raises pigs and whoever teaches his son Greek wisdom; the flags mark the two acts. The land near Jerusalem had been destroyed in the civil war, so the omer and the two loaves came from distant places; the flags mark the destruction and the usual fields. -/
namespace Talmud.CursedIsHeWhoRaisesPigs
open Catalog

def words : List String := ["אותה", "שעה", "אמרו", "ארור", "אדם", "שיגדל", "חזירים", "וארור", "אדם", "שילמד", "לבנו", "חכמת", "יוונית", "ועל", "אותה", "שנה", "שנינו", "מעשה", "ובא", "עומר", "מגגות", "צריפים", "ושתי", "הלחם", "מבקעת", "עין", "סוכר"]

abbrev cursed (raisesPigs teachesGreekWisdom : Bool) : Bool := raisesPigs || teachesGreekWisdom
abbrev omerFromNear (landDestroyed : Bool) (usualFields : Bool) : Bool := usualFields && !landDestroyed

theorem textualCase (g r : Bool) :
    ((words.drop 3).take 4 = ["ארור", "אדם", "שיגדל", "חזירים"]) ∧
    (cursed true g = true ∧ cursed r true = true ∧ cursed false false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases r <;> decide

theorem consequence (u : Bool) :
    ((words.drop 17).take 5 = ["מעשה", "ובא", "עומר", "מגגות", "צריפים"]) ∧
    (omerFromNear true u = false ∧ omerFromNear false true = true) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

end Talmud.CursedIsHeWhoRaisesPigs
