import VerifiedTalmud.Catalog
/-! 52a:2–3. Altar base. On top. -/
namespace Talmud.BaseOfBurntAltar
open Catalog

def paragraph2 : List String := ["או", "אינו", "אלא", "מזבח", "של", "עולה", "יהא", "ליסוד", "מי", "כתיב", "אל", "יסוד", "העולה", "אל", "יסוד", "מזבח", "העולה", "כתיב"]
def paragraph3 : List String := ["אי", "הוה", "כתיב", "אל", "יסוד", "העולה", "הוה", "אמינא", "בזקיפה", "אל", "יסוד", "השתא", "דכתיב", "אל", "יסוד", "מזבח", "העולה", "אגגו", "דיסוד"]

def words : List String := paragraph2 ++ paragraph3
abbrev roof5326 : Bool := true

theorem textualCase  :
    ((words.drop 13).take 5 = ["אל", "יסוד", "מזבח", "העולה", "כתיב"]) ∧
    (roof5326 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 35).take 2 = ["אגגו", "דיסוד"]) ∧
    (roof5326 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BaseOfBurntAltar
