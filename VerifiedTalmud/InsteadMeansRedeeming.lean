import VerifiedTalmud.Catalog
/-! 27a:1–2. In place. The flag says whether altar sanctity. -/
namespace Talmud.InsteadMeansRedeeming
open Catalog

def paragraph1 : List String := ["(ויקרא", "יג,", "כג)", "ואם", "תחתיה", "תעמוד", "הבהרת"]
def paragraph2 : List String := ["דאחולי", "דכתיב", "(ישעיהו", "ס,", "יז)", "תחת", "הנחושת", "אביא", "זהב", "והלכך", "גבי", "קדשי", "מזבח", "דעבדין", "תמורה", "לישנא", "דאתפוסי", "הוא", "גבי", "קדשי", "בדק", "הבית", "דלא", "עבדין", "תמורה", "לישנא", "דאחולי", "הוא"]

def words : List String := paragraph1 ++ paragraph2
abbrev substitution5506 (altar : Bool) : Bool := altar

theorem textualCase  :
    ((words.drop 3).take 4 = ["ואם", "תחתיה", "תעמוד", "הבהרת"]) ∧
    (substitution5506 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 25).take 7 = ["גבי", "קדשי", "בדק", "הבית", "דלא", "עבדין", "תמורה"]) ∧
    (substitution5506 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.InsteadMeansRedeeming
