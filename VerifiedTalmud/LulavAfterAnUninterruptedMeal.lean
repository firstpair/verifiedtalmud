import VerifiedTalmud.Catalog
/-! 38a:6–7. Assume no earlier taking. Distinguish a recommendation to interrupt from the remaining daylight window. Use the later answer pairing two rabbinic duties. The traveler detail is adduced against the first-day setting. -/
namespace Talmud.LulavAfterAnUninterruptedMeal
open Catalog

def paragraph6 : List String := ["א\"ר", "זירא", "מאי", "קושיא", "דלמא", "מצוה", "לאפסוקי", "ואי", "לא", "פסיק", "יטול", "בין", "הערבים", "שכל", "היום", "כשר", "ללולב", "אלא", "אמר", "ר'", "זירא", "לעולם", "כדאמרינן", "מעיקרא", "ודקשיא", "לך", "הא", "דאורייתא", "הא", "דרבנן", "הכא", "ביום", "טוב", "שני", "דרבנן", "עסקינן"]
def paragraph7 : List String := ["דיקא", "נמי", "מדקתני", "מי", "שבא", "בדרך", "ואין", "בידו", "לולב", "דאי", "ס\"ד", "ביו\"ט", "ראשון", "מי", "שרי:"]

def words : List String := paragraph6 ++ paragraph7
abbrev stillPossible (taken daylight : Bool) := !taken && daylight
abbrev comparable (second : Bool) := second

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["א\"ר", "זירא"]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 4).take 13 = ["דלמא", "מצוה", "לאפסוקי", "ואי", "לא", "פסיק", "יטול", "בין", "הערבים", "שכל", "היום", "כשר", "ללולב"]) ∧
    (stillPossible false d = d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (s : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 30).take 6 = ["הכא", "ביום", "טוב", "שני", "דרבנן", "עסקינן"] ∧
     (words.drop 45).take 6 = ["דאי", "ס\"ד", "ביו\"ט", "ראשון", "מי", "שרי:"]) ∧
    (comparable s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LulavAfterAnUninterruptedMeal
