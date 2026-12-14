import VerifiedTalmud.Catalog
/-! 86a:13–14. A true flag means the place has that custom. He cannot make the workers come early for it. A true flag means the mishna is read with the added clause about one who stipulated food. -/
namespace Talmud.LocalCustomAndStipulatedFood
open Catalog

def paragraph13 : List String := ["הכל", "כמנהג", "המדינה", "וכו'", "הכל", "לאתויי", "מאי", "לאתויי", "באתרא", "דנהיגי", "מכרך", "ריפתא", "ומשתה", "אנפקא", "דאי", "אמר", "להו", "קדימו", "ואייתי", "לכו", "אמרו", "לו", "לא", "כל", "כמינך"]
def paragraph14 : List String := ["מעשה", "ברבן", "יוחנן", "בן", "מתיא", "שאמר", "לבנו", "צא", "ושכור", "וכו'", "מעשה", "לסתור", "חסורי", "מחסרא", "והכי", "קתני", "ואם", "פסק", "להן", "מזונות"]

def words : List String := paragraph13 ++ paragraph14
abbrev owed (custom : Bool) := custom
abbrev storyFits (supplied : Bool) := supplied

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-matia» then decide ((words.drop 27).take 3 = ["יוחנן", "בן", "מתיא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rabbi-yochanan-b-matia» = true ∧
     (words.drop 8).take 6 = ["באתרא", "דנהיגי", "מכרך", "ריפתא", "ומשתה", "אנפקא"]) ∧
    (owed c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (s : Bool) :
    (inPassage «rabbi-yochanan-b-matia» = true ∧
     (words.drop 37).take 8 = ["חסורי", "מחסרא", "והכי", "קתני", "ואם", "פסק", "להן", "מזונות"]) ∧
    (storyFits s = true ↔ s = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.LocalCustomAndStipulatedFood
