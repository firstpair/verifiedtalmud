import VerifiedTalmud.Catalog
/-! 82b:16–19. Rava contrasts tying the inner prohibition to the Sanctuary prohibition with testing the proper place independently. These offerings belong in the Sanctuary and lack an initial inner service. The dilemma remains open. Assume the independent place test. The inner chamber was initially proper. The disputed flag records whether finishing and leaving terminate that permission. -/
namespace Talmud.RavasQuestionsAboutTheInnerChamber
open Catalog

def paragraph16 : List String := ["בעי", "רבא", "פר", "העלם", "דבר", "של", "צבור", "ושעיר", "עבודת", "כוכבים", "שהכניס", "דמן", "לפני", "ולפנים", "מהו"]
def paragraph17 : List String := ["מי", "אמרי'", "אל", "הקודש", "פנימה", "כל", "היכא", "דקרינן", "אל", "הקודש", "קרינן", "ליה", "פנימה", "כל", "היכא", "דלא", "קרינן", "אל", "הקודש", "לא", "קרינן", "פנימה", "או", "דלמא", "שלא", "במקומן", "הוא"]
def paragraph18 : List String := ["ואם", "תימצי", "לומר", "שלא", "במקומן", "הוא", "פר", "ושעיר", "של", "יום", "הכיפורים", "שהזה", "מדמן", "על", "הבדים", "והוציאן", "להיכל", "והכניסן", "מהו"]
def paragraph19 : List String := ["מי", "אמרינן", "מקומן", "הוא", "או", "דלמא", "הואיל", "ונפק", "נפק"]

def words : List String := paragraph16 ++ paragraph17 ++ paragraph18 ++ paragraph19
abbrev excluded1436 (byPlace sanctuaryForbidden originalPlace finished : Bool) := if byPlace then !originalPlace || finished else sanctuaryForbidden

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 10 = ["בעי", "רבא", "פר", "העלם", "דבר", "של", "צבור", "ושעיר", "עבודת", "כוכבים"] ∧
     (words.drop 28).take 14 = ["כל", "היכא", "דלא", "קרינן", "אל", "הקודש", "לא", "קרינן", "פנימה", "או", "דלמא", "שלא", "במקומן", "הוא"]) ∧
    (excluded1436 p false false false = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 57).take 4 = ["והוציאן", "להיכל", "והכניסן", "מהו"] ∧
     (words.drop 61).take 9 = ["מי", "אמרינן", "מקומן", "הוא", "או", "דלמא", "הואיל", "ונפק", "נפק"]) ∧
    ((excluded1436 true false true f = excluded1436 true false false false) ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavasQuestionsAboutTheInnerChamber
