import VerifiedTalmud.Catalog
/-! 14b:12–13. Side 0 is west, 1 south, 2 the southwest horn. It is brought to the southwest horn, opposite its edge. “Before the Lord” suggests the west and “in front of the altar” the south; only the southwest corner satisfies both. -/
namespace Talmud.MealOfferingAtTheSouthwestHorn
open Catalog

def paragraph12 : List String := ["מגישה", "בקרן", "דרומית", "מערבית", "כנגד", "חודה", "של", "קרן", "ודיו", "מנלן"]
def paragraph13 : List String := ["דכתיב", "(ויקרא", "ו,", "ז)", "וזאת", "תורת", "המנחה", "הקרב", "אותה", "בני", "אהרן", "לפני", "ה'", "אל", "פני", "המזבח", "ותניא", "לפני", "ה'", "יכול", "במערב", "ת\"ל", "אל", "פני", "המזבח", "אי", "אל", "פני", "המזבח", "יכול", "בדרום", "ת\"ל", "לפני", "ה'", "הא", "כיצד", "מגישה", "בקרן", "דרומית", "מערבית", "כנגד", "חודה", "של", "קרן", "ודיו"]

def words : List String := paragraph12 ++ paragraph13
abbrev fits (side : Nat) : Bool := side == 2
abbrev west (side : Nat) : Bool := side == 0 || side == 2
abbrev south (side : Nat) : Bool := side == 1 || side == 2

theorem textualCase  :
    ((words.drop 0).take 4 = ["מגישה", "בקרן", "דרומית", "מערבית"]) ∧
    (fits 2 = true ∧ fits 0 = false ∧ fits 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 27).take 4 = ["לפני", "ה'", "יכול", "במערב"]) ∧
    (west 2 = true ∧ south 2 = true ∧ south 0 = false ∧ west 1 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MealOfferingAtTheSouthwestHorn
