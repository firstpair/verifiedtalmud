import VerifiedTalmud.Catalog
/-! 36a:10–11. The first flag marks wheat flour, the second that the ruling was taught explicitly for barley. Had only wheat been taught, one would have said no blessing is said over barley flour; teaching barley shows one blesses even over it. -/
namespace Talmud.BlessingOverBarleyFlour
open Catalog

def paragraph10 : List String := ["ולשמעינן", "דחיטי", "וכ\"ש", "דשערי"]
def paragraph11 : List String := ["אי", "אשמעינן", "דחיטי", "הוה", "אמינא", "ה\"מ", "דחיטי", "אבל", "דשערי", "לא", "לבריך", "עליה", "כלל", "קמ\"ל"]

def words : List String := paragraph10 ++ paragraph11
abbrev blesses (wheat taught : Bool) : Bool := wheat || taught

theorem textualCase (t : Bool) :
    ((words.drop 0).take 4 = ["ולשמעינן", "דחיטי", "וכ\"ש", "דשערי"]) ∧
    (blesses true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (x : Bool) :
    ((words.drop 4).take 13 = ["אי", "אשמעינן", "דחיטי", "הוה", "אמינא", "ה\"מ", "דחיטי", "אבל", "דשערי", "לא", "לבריך", "עליה", "כלל"]) ∧
    (blesses false false = false ∧ blesses false true = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.BlessingOverBarleyFlour
