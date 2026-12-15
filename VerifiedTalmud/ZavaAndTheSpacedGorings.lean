import VerifiedTalmud.Catalog
/-! 24a:1–2. If an ox that gored at intervals is forewarned, then one that gored in succession all the more so. The first flag is that spaced gorings make it liable; the second that the gorings came in succession. The verse makes a man’s status depend on the number of sightings and a woman’s on days. The first flag is that the person is male; the second that status depends on the count of sightings. -/
namespace Talmud.ZavaAndTheSpacedGorings
open Catalog

def paragraph1 : List String := ["ריחק", "נגיחותיו", "חייב", "קירב", "נגיחותיו", "לא", "כל", "שכן", "אמרו", "ליה", "זבה", "תוכיח", "שריחקה", "ראיותיה", "טמאה", "קירבה", "ראיותיה", "טהורה"]
def paragraph2 : List String := ["אמר", "להן", "הרי", "הוא", "אומר", "(ויקרא", "טו,", "ג)", "וזאת", "תהיה", "טמאתו", "בזובו", "תלה", "הכתוב", "את", "הזב", "בראיות", "ואת", "הזבה", "בימים"]

def words : List String := paragraph1 ++ paragraph2
abbrev liableSuccessive (spacedLiable successive : Bool) : Bool := spacedLiable && successive
abbrev zavByCount (male byCount : Bool) : Bool := if male then byCount else !byCount

theorem textualCase (s : Bool) :
    ((words.drop 0).take 8 = ["ריחק", "נגיחותיו", "חייב", "קירב", "נגיחותיו", "לא", "כל", "שכן"]) ∧
    (liableSuccessive true true = true ∧ liableSuccessive false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (d : Bool) :
    ((words.drop 30).take 8 = ["תלה", "הכתוב", "את", "הזב", "בראיות", "ואת", "הזבה", "בימים"]) ∧
    (zavByCount true true = true ∧ zavByCount false true = false ∧ zavByCount false d = !d) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.ZavaAndTheSpacedGorings
