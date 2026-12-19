import VerifiedTalmud.Catalog
/-! 50a:7. The flag says whether he dug. Must also cover. -/
namespace Talmud.OpenerAlsoMustCover
open Catalog

def words : List String := ["ואי", "כתב", "רחמנא", "כי", "יכרה", "הוה", "אמינא", "כרייה", "הוא", "דבעי", "כסוי", "משום", "דעבד", "מעשה", "אבל", "פותח", "דלא", "עבד", "מעשה", "אימא", "כסוי", "נמי", "לא", "בעי", "קמ\"ל"]

abbrev mustCover3491 (dug : Bool) : Bool := true

theorem textualCase  :
    ((words.drop 0).take 5 = ["ואי", "כתב", "רחמנא", "כי", "יכרה"]) ∧
    (mustCover3491 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 14).take 11 = ["אבל", "פותח", "דלא", "עבד", "מעשה", "אימא", "כסוי", "נמי", "לא", "בעי", "קמ\"ל"]) ∧
    (mustCover3491 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OpenerAlsoMustCover
