import VerifiedTalmud.Catalog
/-! 66b:3. Soft and malleable. “Fresh ears in his sack.” -/
namespace Talmud.SoftAndMalleable
open Catalog

def words : List String := ["כרמל", "רך", "ומל", "וכן", "הוא", "אומר", "(מלכים", "ב", "ד,", "מב)", "ואיש", "בא", "מבעל", "שלישה", "ויבא", "לאיש", "האלהים", "לחם", "ביכורים", "ועשרים", "לחם", "שעורים", "וכרמל", "בצקלונו", "ויאמר", "תן", "לעם", "ויאכלו", "בא", "ויצק", "לנו", "ואכלנו", "ונוה", "היה"]

abbrev karmel2966 : List String := ["rakh","mal"]

theorem textualCase  :
    ((words.drop 0).take 3 = ["כרמל", "רך", "ומל"]) ∧
    (karmel2966 = ["rakh","mal"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 22).take 2 = ["וכרמל", "בצקלונו"]) ∧
    (karmel2966.length = 2) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SoftAndMalleable
