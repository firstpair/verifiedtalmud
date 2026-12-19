import VerifiedTalmud.Catalog
/-! 13b:14–15. What? Taught. -/
namespace Talmud.TaughtAndOmitted
open Catalog

def paragraph14 : List String := ["תנא", "ושייר", "מאי", "שייר", "דהאי", "שייר", "ותו", "והא", "אין", "בין", "קתני", "אלא", "תנא", "באיסורי", "קא", "מיירי", "בתפלות", "לא", "מיירי", "ואי", "בעית", "אימא", "באמצעייתא", "נמי", "לא", "מצלי", "כ\"ד"]
def paragraph15 : List String := ["ולא", "והתניא", "אין", "בין", "ג'", "שניות", "לשבע", "אחרונות", "אלא", "שבאלו", "מתריעין", "ונועלין", "את", "החנויות", "הא", "לכל", "דבריהן", "זה", "וזה", "שוין", "וכי", "תימא", "הכא", "נמי", "תנא", "ושייר", "והא", "אין", "בין", "קתני"]

def words : List String := paragraph14 ++ paragraph15
abbrev omitted4071 : Bool := true

theorem textualCase  :
    ((words.drop 0).take 4 = ["תנא", "ושייר", "מאי", "שייר"]) ∧
    (omitted4071 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 7).take 4 = ["והא", "אין", "בין", "קתני"]) ∧
    (omitted4071 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TaughtAndOmitted
