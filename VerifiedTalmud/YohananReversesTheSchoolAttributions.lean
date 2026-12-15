import VerifiedTalmud.Catalog
/-! 10a:2. In school order Shammai then Hillel, false marks prohibition and true permission. The subject is the schools, not their founders. Rabbi Yoḥanan proposes reversing the attribution. Swapping the opposite ordering yields the pestle pattern. The model does not select which source to emend. -/
namespace Talmud.YohananReversesTheSchoolAttributions
open Catalog

def words : List String := ["אלא", "אי", "קשיא", "הא", "קשיא", "בית", "שמאי", "אומרים", "אין", "נוטלין", "את", "העלי", "לקצב", "עליו", "בשר", "ובית", "הלל", "מתירין", "אלמא", "גבי", "שמחת", "יום", "טוב", "בית", "שמאי", "לחומרא", "ובית", "הלל", "לקולא", "ורמינהי", "השוחט", "חיה", "ועוף", "בית", "שמאי", "וכולי", "אמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]

abbrev pestle : Bool × Bool := (false,true)
abbrev reverseViews (p : Bool × Bool) := p.swap

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 2 = ["רבי", "יוחנן"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 13 = ["בית", "שמאי", "אומרים", "אין", "נוטלין", "את", "העלי", "לקצב", "עליו", "בשר", "ובית", "הלל", "מתירין"]) ∧
    (pestle.1 = false ∧ pestle.2 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 36).take 5 = ["אמר", "רבי", "יוחנן", "מוחלפת", "השיטה"]) ∧
    (reverseViews (true,false) = pestle ∧ reverseViews pestle ≠ pestle) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.YohananReversesTheSchoolAttributions
