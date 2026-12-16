import VerifiedTalmud.Catalog
/-! 70b:12. The mishnah distinguishes opened and sealed wine barrels under the stated circumstances of entry. The passage attributes permission in wartime to lack of time for libation. Only the open barrels change status. -/
namespace Talmud.BarrelsInPeaceAndWar
open Catalog

def words : List String := ["מתני׳", "בולשת", "שנכנסה", "לעיר", "בשעת", "שלום", "חביות", "פתוחות", "אסורות", "סתומות", "מותרות", "בשעת", "מלחמה", "אלו", "ואלו", "מותרות", "לפי", "שאין", "פנאי", "לנסך:", "גמ׳"]

abbrev forbidden474 (peace opened : Bool) := peace && opened

theorem textualCase (o : Bool) :
    ((words.drop 4).take 7 = ["בשעת", "שלום", "חביות", "פתוחות", "אסורות", "סתומות", "מותרות"]) ∧
    (forbidden474 true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (o : Bool) :
    ((words.drop 11).take 9 = ["בשעת", "מלחמה", "אלו", "ואלו", "מותרות", "לפי", "שאין", "פנאי", "לנסך:"]) ∧
    (forbidden474 true o ≠ forbidden474 false o ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BarrelsInPeaceAndWar
