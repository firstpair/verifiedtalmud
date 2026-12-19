import VerifiedTalmud.Catalog
/-! 2b:1–2. A vow. The flag says whether fulfilled. -/
namespace Talmud.VowOrGift
open Catalog

def paragraph1 : List String := ["נדר", "הוא", "אלא", "אם", "כמה", "שנדרת", "עשית", "יהא", "נדר", "ואם", "לא", "נדבה", "יהא"]
def paragraph2 : List String := ["ונדבה", "מי", "שרי", "לשנויי", "בה"]

def words : List String := paragraph1 ++ paragraph2
abbrev gift4579 (fulfilled : Bool) : Bool := !fulfilled

theorem textualCase  :
    ((words.drop 3).take 6 = ["אם", "כמה", "שנדרת", "עשית", "יהא", "נדר"]) ∧
    (gift4579 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 5 = ["ונדבה", "מי", "שרי", "לשנויי", "בה"]) ∧
    (gift4579 false = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.VowOrGift
