import VerifiedTalmud.Catalog
/-! 85b:7–9. The flags say whether the vessels are the buyer’s and whether he lifted the goods. It speaks of the buyer’s vessels. -/
namespace Talmud.WhoseVessels
open Catalog

def paragraph7 : List String := ["אלא", "פשוט", "לה", "מהא", "ברשות", "מוכר", "לא", "קנה", "עד", "שיגביהנה", "או", "עד", "שיוציאנה", "מרשותו", "מאי", "לאו", "בכליו", "דלוקח", "לא", "בכליו", "דמוכר"]
def paragraph8 : List String := ["ומדרישא", "בכליו", "דמוכר", "סיפא", "נמי", "בכליו", "דמוכר", "אימא", "סיפא", "ברשות", "לוקח", "כיון", "שקיבל", "עליו", "מוכר", "קנה", "לוקח", "ואי", "בכליו", "דמוכר", "אמאי", "קנה", "לוקח", "סיפא", "אתאן", "לכליו", "דלוקח"]
def paragraph9 : List String := ["ומאי", "פסקא", "סתמא", "דמילתא", "בי", "מוכר", "מאני", "דמוכר", "שכיחי", "בי", "לוקח", "מאני", "דלוקח", "שכיחי"]

def words : List String := paragraph7 ++ paragraph8 ++ paragraph9
abbrev acquired2263 (buyerVessels lifted : Bool) := buyerVessels || lifted

theorem textualCase  :
    ((words.drop 4).take 6 = ["ברשות", "מוכר", "לא", "קנה", "עד", "שיגביהנה"]) ∧
    (acquired2263 false false = false ∧ acquired2263 false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 44).take 4 = ["סיפא", "אתאן", "לכליו", "דלוקח"]) ∧
    (acquired2263 true false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoseVessels
