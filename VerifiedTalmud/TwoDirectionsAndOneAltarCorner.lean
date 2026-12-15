import VerifiedTalmud.Catalog
/-! 63b:4–5. Model the first baraita by the intersection of west and south at the altar’s boundary. For a corner let false represent east or north respectively. Leave the later alternative interpretation separate. -/
namespace Talmud.TwoDirectionsAndOneAltarCorner
open Catalog

def paragraph4 : List String := ["ומנחה", "גופה", "מנלן", "דתניא", "(ויקרא", "ו,", "ז)", "לפני", "ה'", "יכול", "במערב", "ת\"ל", "(ויקרא", "ו,", "ז)", "אל", "פני", "המזבח"]
def paragraph5 : List String := ["אי", "אל", "פני", "המזבח", "יכול", "בדרום", "ת\"ל", "לפני", "ה'", "הא", "כיצד", "מגישה", "בקרן", "מערבית", "דרומית", "כנגד", "חודה", "של", "קרן", "ודיו"]

def words : List String := paragraph4 ++ paragraph5
abbrev satisfies (west south : Bool) := west && south

theorem textualCase (s : Bool) :
    ((words.drop 7).take 4 = ["לפני", "ה'", "יכול", "במערב"] ∧
     (words.drop 15).take 3 = ["אל", "פני", "המזבח"]) ∧
    (satisfies true s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (w s : Bool) :
    ((words.drop 29).take 9 = ["מגישה", "בקרן", "מערבית", "דרומית", "כנגד", "חודה", "של", "קרן", "ודיו"]) ∧
    (satisfies w s = true ↔ w = true ∧ s = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> cases s <;> decide

end Talmud.TwoDirectionsAndOneAltarCorner
