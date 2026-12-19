import VerifiedTalmud.Catalog
/-! 117a:14–15. Builds and lives. The flag says whose view; pays rent. -/
namespace Talmud.HouseAndUpperStory
open Catalog

def paragraph14 : List String := ["מתני׳", "הבית", "והעלייה", "של", "שנים", "שנפלו", "אמר", "בעל", "העלייה", "לבעל", "הבית", "לבנות", "והוא", "אינו", "רוצה", "לבנות", "הרי", "בעל", "העלייה", "בונה", "את", "הבית", "ודר", "בתוכה", "עד", "שיתן", "לו", "את", "יציאותיו"]
def paragraph15 : List String := ["ר'", "יהודה", "אומר", "אף", "זה", "דר", "בתוך", "של", "חבירו", "צריך", "להעלות", "לו", "שכר", "אלא", "בעל", "העלייה", "בונה", "את", "הבית", "ואת", "העלייה", "מקרה", "את", "העליונה", "ויושב", "בבית", "עד", "שיתן", "לו", "את", "יציאותיו:"]

def words : List String := paragraph14 ++ paragraph15
abbrev rent4100 (yehuda : Bool) : Bool := yehuda

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 29).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 16).take 8 = ["הרי", "בעל", "העלייה", "בונה", "את", "הבית", "ודר", "בתוכה"]) ∧
    (rent4100 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 29).take 13 = ["ר'", "יהודה", "אומר", "אף", "זה", "דר", "בתוך", "של", "חבירו", "צריך", "להעלות", "לו", "שכר"]) ∧
    (rent4100 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HouseAndUpperStory
