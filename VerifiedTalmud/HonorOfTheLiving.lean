import VerifiedTalmud.Catalog
/-! 47a:3–4. Do not eulogize me in towns. The living. -/
namespace Talmud.HonorOfTheLiving
open Catalog

def paragraph3 : List String := ["ת\"ש", "אמר", "להן", "אל", "תספדוני", "בעיירות", "ואי", "אמרת", "יקרא", "דחיי", "מאי", "נפקא", "ליה", "מינה", "קסבר", "ליתייקרו", "ביה", "ישראל", "טפי"]
def paragraph4 : List String := ["ת\"ש", "הלינו", "לכבודו", "להביא", "לו", "ארון", "ותכריכין", "אינו", "עובר", "עליו", "מאי", "לאו", "לכבודו", "של", "מת", "לא", "לכבודו", "של", "חי"]

def words : List String := paragraph3 ++ paragraph4
abbrev forLiving3562 : Bool := true

theorem textualCase  :
    ((words.drop 1).take 5 = ["אמר", "להן", "אל", "תספדוני", "בעיירות"]) ∧
    (forLiving3562 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 34).take 4 = ["לא", "לכבודו", "של", "חי"]) ∧
    (forLiving3562 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HonorOfTheLiving
