import VerifiedTalmud.Catalog
/-! 39b:14. An alternative narrative, not an additional scene required in the preceding account. -/
namespace Talmud.ChutzpitVariant
open Catalog

def opening : List String := ["ואיכא", "דאמרי", "לישנא", "דחוצפית", "המתורגמן", "חזא", "דהוה", "גריר", "ליה", "דבר", "אחר"]
def lament : List String := ["אמר", "פה", "שהפיק", "מרגליות", "ילחך", "עפר"]

def alternate (subject : Person) (line : List String) :=
  subject = «chutspit-the-translator» ∧ line = opening ++ lament

theorem marker (l : List String) (h : alternate «chutspit-the-translator» l) : l.take 2 = ["ואיכא","דאמרי"] := by
  rw [h.2]
  decide

theorem contrast (l : List String) (h : alternate «chutspit-the-translator» l) :
    (l[14]?,l[16]?) = (some "מרגליות",some "עפר") := by
  rw [h.2]
  decide

end Talmud.ChutzpitVariant
