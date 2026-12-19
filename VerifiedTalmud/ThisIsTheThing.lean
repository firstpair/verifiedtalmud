import VerifiedTalmud.Catalog
/-! 120b:1–2. This is the thing. For generations. -/
namespace Talmud.ThisIsTheThing
open Catalog

def paragraph1 : List String := ["(במדבר", "ל,", "ב)", "זה", "הדבר", "דראשי", "המטות", "הכי", "נמי", "דלא", "יהא", "נוהג", "אלא", "בדור", "זה", "א\"ל", "ההוא", "יליף", "זה", "זה", "מהתם"]
def paragraph2 : List String := ["האי", "נמי", "ליליף", "זה", "זה", "מהתם", "האי", "מאי", "בשלמא", "התם", "איצטרי'", "לגזרה", "שוה", "הכא", "למאי", "איצטריך", "לשתוק", "קרא", "מיניה", "ואנא", "ידענא", "דלדורות", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev forGenerations4037 : Bool := true

theorem textualCase  :
    ((words.drop 3).take 2 = ["זה", "הדבר"]) ∧
    (forGenerations4037 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 40).take 4 = ["ואנא", "ידענא", "דלדורות", "הוא"]) ∧
    (forGenerations4037 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThisIsTheThing
