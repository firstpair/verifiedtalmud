import VerifiedTalmud.Catalog
/-! 58b:13. The flags mark that the animal is not a tereifa and that eating it is not dangerous. The mishna’s list of sick animals are kosher, being neither. It is not a tereifa, but it is forbidden because of danger to life. -/
namespace Talmud.PoisonedOrBittenAnimal
open Catalog

def words : List String := ["מתני׳", "אחוזת", "הדם", "והמעושנת", "והמצוננת", "ושאכלה", "הרדופני", "ושאכלה", "צואת", "תרנגולים", "או", "ששתת", "מים", "הרעים", "כשרה", "אכלה", "סם", "המות", "או", "שהכישה", "נחש", "מותרת", "משום", "טרפה", "ואסורה", "משום", "סכנת", "נפשות:"]

abbrev permitted (notTereifa notDangerous : Bool) : Bool := notTereifa && notDangerous

theorem textualCase (t d : Bool) :
    ((words.drop 10).take 5 = ["או", "ששתת", "מים", "הרעים", "כשרה"]) ∧
    (permitted t d = true ↔ t = true ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases d <;> decide

theorem consequence  :
    ((words.drop 21).take 7 = ["מותרת", "משום", "טרפה", "ואסורה", "משום", "סכנת", "נפשות:"]) ∧
    (permitted true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PoisonedOrBittenAnimal
