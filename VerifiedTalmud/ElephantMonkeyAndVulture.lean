import VerifiedTalmud.Catalog
/-! 58b:9–10. The flags mark that the condition was from the mother’s womb and that it came after birth. One blesses “Who makes creatures different” for one so from birth; for one afflicted later, “the true Judge”. The elephant, the monkey and the vulture: three. -/
namespace Talmud.ElephantMonkeyAndVulture
open Catalog

def paragraph9 : List String := ["ל\"ק", "הא", "ממעי", "אמו", "הא", "בתר", "דאיתיליד", "דיקא", "נמי", "דקתני", "דומיא", "דקטע", "שמע", "מינה"]
def paragraph10 : List String := ["ת\"ר", "הרואה", "פיל", "קוף", "וקפוף", "אומר", "ברוך", "משנה", "את", "הבריות", "ראה", "בריות", "טובות", "ואילנות", "טובות", "אומר", "ברוך", "שככה", "לו", "בעולמו:"]

def words : List String := paragraph9 ++ paragraph10
abbrev differentCreatures (fromWomb : Bool) (afterBirth : Bool) : Bool := fromWomb && !afterBirth
abbrev sightings (elephant monkey vulture : Nat) : Nat := elephant + monkey + vulture

theorem textualCase (w a : Bool) :
    ((words.drop 1).take 6 = ["הא", "ממעי", "אמו", "הא", "בתר", "דאיתיליד"]) ∧
    (differentCreatures w a = true ↔ w = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases a <;> decide

theorem consequence (e m v : Nat) :
    ((words.drop 15).take 9 = ["הרואה", "פיל", "קוף", "וקפוף", "אומר", "ברוך", "משנה", "את", "הבריות"]) ∧
    (e = 1 → m = 1 → v = 1 → sightings e m v = 3) := by
  refine ⟨by decide, ?_⟩
  unfold sightings
  omega

end Talmud.ElephantMonkeyAndVulture
