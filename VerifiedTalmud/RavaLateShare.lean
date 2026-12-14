import VerifiedTalmud.Catalog
/-! 73a:11. Take four and six as amounts in the same measure, as the objection of the Rabbis presents them. The objection depends on a larger share after waiting from Nisan to Iyar. Subtraction is truncated at zero. -/
namespace Talmud.RavaLateShare
open Catalog

def words : List String := ["אמרו", "ליה", "רבנן", "לרבא", "קא", "אכיל", "מר", "רבית", "דכולי", "עלמא", "שקלי", "ארבעה", "ומסלקי", "לאריסא", "בניסן", "מר", "נטר", "להו", "עד", "אייר", "ושקיל", "שיתא"]

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 3).take 1 = ["לרבא"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 10).take 2 = ["שקלי", "ארבעה"] ∧
     (words.drop 20).take 2 = ["ושקיל", "שיתא"]) ∧
    (a = 4 → b = 6 → b - a = 2 ∧ 2*b = 3*a) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (a b : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 14).take 6 = ["בניסן", "מר", "נטר", "להו", "עד", "אייר"]) ∧
    (b ≤ a → b - a = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RavaLateShare
