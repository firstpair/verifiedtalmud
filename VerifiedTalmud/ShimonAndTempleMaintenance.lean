import VerifiedTalmud.Catalog
/-! 20a:6–7. The initial proposal invokes the shared burnt-offering designation of a bird. The test records eligibility for this analogy alone. Consecration for Temple maintenance excludes substitution even when the suggested designation is granted. -/
namespace Talmud.ShimonAndTempleMaintenance
open Catalog

def paragraph6 : List String := ["קס\"ד", "היינו", "טעמא", "דר\"ש", "גבי", "מפריש", "נקבה", "לעולתו", "משום", "הכי", "עושה", "תמורה", "דהאיכא", "שם", "עולה", "עליה", "גבי", "עולת", "העוף"]
def paragraph7 : List String := ["אלא", "מעתה", "בכהן", "גדול", "שהפריש", "פרה", "לפרו", "תיקדוש", "דהאיכא", "פרת", "חטאת", "קדשי", "בדק", "הבית", "הוא", "וקדשי", "בדק", "הבית", "לא", "עבדי", "תמורה"]

def words : List String := paragraph6 ++ paragraph7
abbrev analogy (sharedDesignation maintenance : Bool) := sharedDesignation && !maintenance

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 3).take 1 = ["דר\"ש"]) else
  false

theorem textualCase  :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 12).take 7 = ["דהאיכא", "שם", "עולה", "עליה", "גבי", "עולת", "העוף"]) ∧
    (analogy true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 30).take 10 = ["קדשי", "בדק", "הבית", "הוא", "וקדשי", "בדק", "הבית", "לא", "עבדי", "תמורה"]) ∧
    (analogy s true = false ∧ analogy true true ≠ analogy true false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

end Talmud.ShimonAndTempleMaintenance
