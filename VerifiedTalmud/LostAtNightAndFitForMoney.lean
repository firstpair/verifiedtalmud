import VerifiedTalmud.Catalog
/-! 22a:13–14. The first flag marks an animal fit to be offered itself, the second fit for its value. Lost at night it is fit for neither, so it is not called lost. It is not fit itself but is fit for its value, so its loss counts. -/
namespace Talmud.LostAtNightAndFitForMoney
open Catalog

def paragraph13 : List String := ["ומי", "אמר", "רבא", "הכי", "והאמר", "רבא", "אבידה", "דלילה", "לא", "שמה", "אבידה"]
def paragraph14 : List String := ["לא", "דמי", "אבידה", "דליליא", "לא", "חזיא", "לא", "לגופה", "ולא", "לדמי", "אבל", "הא", "נהי", "דלגופה", "לא", "חזיא", "לדמי", "חזיא"]

def words : List String := paragraph13 ++ paragraph14
abbrev countsAsLost (fitItself fitForMoney : Bool) : Bool := fitItself || fitForMoney

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 3 = ["ומי", "אמר", "רבא"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["אבידה", "דלילה", "לא", "שמה", "אבידה"]) ∧
    (countsAsLost false false = false ∧ countsAsLost true m = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rava» = true ∧
     (words.drop 24).take 5 = ["דלגופה", "לא", "חזיא", "לדמי", "חזיא"]) ∧
    (countsAsLost false true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.LostAtNightAndFitForMoney
