import VerifiedTalmud.Catalog
/-! 113b:5. Two beds and blankets. Two beds and a mat. -/
namespace Talmud.BedsForRichAndPoor
open Catalog

def words : List String := ["ולא", "ימשכננו", "דברים", "שעושין", "בהן", "אוכל", "נפש", "ונותן", "מטה", "ומטה", "ומצע", "לעשיר", "מטה", "ומטה", "ומפץ", "לעני", "לו", "אבל", "לא", "לאשתו", "ולא", "לבניו", "ולבנותיו"]

abbrev left2993 (rich : Bool) : List String := if rich then ["bed","bed","blankets"] else ["bed","bed","mat"]

theorem textualCase  :
    ((words.drop 7).take 5 = ["ונותן", "מטה", "ומטה", "ומצע", "לעשיר"]) ∧
    (left2993 true = ["bed","bed","blankets"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 12).take 4 = ["מטה", "ומטה", "ומפץ", "לעני"]) ∧
    (left2993 false = ["bed","bed","mat"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.BedsForRichAndPoor
