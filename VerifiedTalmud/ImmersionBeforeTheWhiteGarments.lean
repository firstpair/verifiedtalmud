import VerifiedTalmud.Catalog
/-! 32b:1. The flag marks the golden garments. If the golden garments, not worn into the Holy of Holies, require immersion, all the more the white garments, which are. The golden garments atone for more, so the argument from them to the white garments fails. -/
namespace Talmud.ImmersionBeforeTheWhiteGarments
open Catalog

def words : List String := ["תנא", "דבי", "רבי", "ישמעאל", "קל", "וחומר", "מה", "בגדי", "זהב", "שאין", "כהן", "נכנס", "בהן", "לפני", "ולפנים", "טעון", "טבילה", "בגדי", "לבן", "שנכנס", "בהן", "לפני", "ולפנים", "אינו", "דין", "שטעון", "טבילה", "איכא", "למפרך", "מה", "לבגדי", "זהב", "שכן", "כפרתן", "מרובה", "אלא", "נפקא", "ליה", "מדרבי"]

abbrev atonement (gold : Bool) : Nat := if gold then 2 else 1
abbrev aFortioriHolds : Bool := decide (atonement false ≥ atonement true)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 3 = ["דבי", "רבי", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 4).take 5 = ["קל", "וחומר", "מה", "בגדי", "זהב"]) ∧
    (atonement true = 2) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 27).take 8 = ["איכא", "למפרך", "מה", "לבגדי", "זהב", "שכן", "כפרתן", "מרובה"]) ∧
    (atonement true > atonement false ∧ aFortioriHolds = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ImmersionBeforeTheWhiteGarments
