import VerifiedTalmud.Catalog
/-! 93b:6–7. Assume effective assistance could be obtained after the alarm. The duty concerns summoning help. The paid keeper must also arrange paid assistance if necessary. -/
namespace Talmud.FreeAndPaidHelpForTheShepherd
open Catalog

def paragraph6 : List String := ["דשמע", "קל", "אריה", "ועל", "אי", "הכי", "אומדין", "אותו", "מאי", "הוה", "ליה", "למעבד", "היה", "לו", "לקדם", "ברועים", "ובמקלות"]
def paragraph7 : List String := ["אי", "הכי", "מאי", "איריא", "שומר", "שכר", "אפי'", "שומר", "חנם", "נמי", "דהא", "מר", "הוא", "דאמר", "שומר", "חנם", "שהיה", "לו", "לקדם", "ברועים", "ובמקלות", "ולא", "קידם", "חייב", "שומר", "חנם", "בחנם", "שומר", "שכר", "בשכר"]

def words : List String := paragraph6 ++ paragraph7
abbrev mustSeek (paid freeAvailable hireAvailable : Bool) := freeAvailable || (paid && hireAvailable)

theorem textualCase (p h : Bool) :
    ((words.drop 12).take 5 = ["היה", "לו", "לקדם", "ברועים", "ובמקלות"] ∧
     (words.drop 31).take 10 = ["שומר", "חנם", "שהיה", "לו", "לקדם", "ברועים", "ובמקלות", "ולא", "קידם", "חייב"]) ∧
    (mustSeek p true h = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases h <;> decide

theorem consequence (f h : Bool) :
    ((words.drop 41).take 6 = ["שומר", "חנם", "בחנם", "שומר", "שכר", "בשכר"]) ∧
    (mustSeek true f h ≠ mustSeek false f h ↔ f = false ∧ h = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.FreeAndPaidHelpForTheShepherd
