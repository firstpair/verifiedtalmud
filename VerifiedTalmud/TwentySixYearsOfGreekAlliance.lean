import VerifiedTalmud.Catalog
/-! 9a:1–2. Persia 34, Greece 180, the Hasmoneans 103 and the house of Herod 103 years during the Temple. From the end of Greek rule the Hasmonean and Herodian periods give 206 years; for 26 of them the Romans kept faith with Israel and did not subjugate them, so they are not counted. -/
namespace Talmud.TwentySixYearsOfGreekAlliance
open Catalog

def paragraph1 : List String := ["מלכות", "פרס", "בפני", "הבית", "שלשים", "וארבע", "שנה", "מלכות", "יון", "בפני", "הבית", "מאה", "ושמונים", "שנה", "מלכות", "חשמונאי", "בפני", "הבית", "מאה", "ושלש", "מלכות", "בית", "הורדוס", "מאה", "ושלש", "מכאן", "ואילך", "צא", "וחשוב", "כמה", "שנים", "אחר", "חורבן", "הבית"]
def paragraph2 : List String := ["אלמא", "מאתן", "ושית", "הוו", "ואת", "אמרת", "מאה", "ושמונים", "הוו", "אלא", "עשרין", "ושית", "שנין", "קמו", "בהימנותייהו", "בהדי", "ישראל", "ולא", "אישתעבדו", "בהו", "ואמטו", "להכי", "לא", "קא", "חשיב", "להו", "כשפשטה", "מלכות", "הרשעה", "על", "ישראל"]

def words : List String := paragraph1 ++ paragraph2
abbrev untilDestruction (hasmonean herod : Nat) : Nat := hasmonean + herod
abbrev secondTempleYears (persia greece hasmonean herod : Nat) : Nat := persia + greece + untilDestruction hasmonean herod

theorem textualCase  :
    ((words.drop 14).take 11 = ["מלכות", "חשמונאי", "בפני", "הבית", "מאה", "ושלש", "מלכות", "בית", "הורדוס", "מאה", "ושלש"]) ∧
    (secondTempleYears 34 180 103 103 = 420) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 43).take 6 = ["אלא", "עשרין", "ושית", "שנין", "קמו", "בהימנותייהו"]) ∧
    (untilDestruction 103 103 = 206 ∧ untilDestruction 103 103 - 180 = 26) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwentySixYearsOfGreekAlliance
