import VerifiedTalmud.Catalog
/-! 65a:5–7. The definition gives one night for each stretch of months. Allotting a night for every three months of the six-month period of youth gives the two nights first proposed. One night as a minor and three as a young woman: in her six months as a young woman a night is due every two months. -/
namespace Talmud.NightsForTheYoungWomanBride
open Catalog

def paragraph5 : List String := ["אלא", "דיהיב", "לה", "אחת", "בימי", "קטנות", "ושתים", "בימי", "נערות", "ואחת", "בימי", "בגרות", "אי", "אמרת", "בשלמא", "בוגרת", "בעלמא", "יהבינן", "לה", "טפי", "כי", "היכי", "דאהני", "קטנות", "בימי", "נערות", "למבצר", "לה", "חדא", "אהני", "נמי", "נערות", "לבגרות", "למבצר", "לה", "חדא"]
def paragraph6 : List String := ["אלא", "אי", "אמרת", "בוגרת", "דעלמא", "לא", "יהבינן", "לה", "טפי", "לא", "ליתב", "לה", "אלא", "בעילת", "מצוה", "ותו", "לא"]
def paragraph7 : List String := ["לעולם", "דיהיב", "לה", "אחת", "בימי", "קטנות", "וג'", "בימי", "נערות", "מי", "סברת", "כל", "תלתא", "ירחי", "חדא", "עונה", "כל", "תרי", "ירחי", "חדא", "עונה"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev nightsInMonths (months monthsPerNight : Nat) : Nat := months / monthsPerNight

theorem textualCase  :
    ((words.drop 3).take 6 = ["אחת", "בימי", "קטנות", "ושתים", "בימי", "נערות"]) ∧
    (nightsInMonths 6 3 = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 69).take 5 = ["כל", "תרי", "ירחי", "חדא", "עונה"]) ∧
    (nightsInMonths 6 2 = 3 ∧ 1 + nightsInMonths 6 2 = 4) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NightsForTheYoungWomanBride
