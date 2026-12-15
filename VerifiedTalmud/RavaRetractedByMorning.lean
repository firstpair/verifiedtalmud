import VerifiedTalmud.Catalog
/-! 37a:1. In the evening Rava ruled one way and in the morning he retracted. The first flag is the evening ruling, the second the morning ruling; the morning ruling, the later one, stands. “May it be His will that you permit forbidden fat too”: whoever permits her without ḥalitza is mockingly expected to permit forbidden fat as well. The Hebrew says only “he said to him”; the English supplies Rav Mesharshiyya, left unnamed here. -/
namespace Talmud.RavaRetractedByMorning
open Catalog

def words : List String := ["באורתא", "אמר", "רבא", "הכי", "ובצפרא", "הדר", "ביה", "א\"ל", "שריתו", "יהא", "רעוא", "דתשתרו", "אף", "תרבא"]

abbrev standingView (evening morning : Bool) : Bool := morning
abbrev mocked (permitsHer permitsFat : Bool) : Bool := !permitsHer || permitsFat

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase  :
    (inPassage «rava» = true ∧
     (words.drop 4).take 3 = ["ובצפרא", "הדר", "ביה"]) ∧
    (standingView true false = false ∧ standingView false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (f : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 9).take 5 = ["יהא", "רעוא", "דתשתרו", "אף", "תרבא"]) ∧
    (mocked true f = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

end Talmud.RavaRetractedByMorning
