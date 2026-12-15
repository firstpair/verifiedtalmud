import VerifiedTalmud.Catalog
/-! 54b:5–6. First flag: the border is said to go up; second: it is said to go down. Only Benjamin’s border goes up without going down, so the place is there. First flag: the site is the highest; second: it was lowered a little. Following “He dwells between his shoulders”, they chose a site a little below the summit. -/
namespace Talmud.BenjaminsBorderGoesOnlyUp
open Catalog

def paragraph5 : List String := ["אייתו", "ספר", "יהושע", "בכולהו", "כתיב", "(יהושע", "יח,", "יד)", "וירד", "ועלה", "הגבול", "ותאר", "הגבול", "בשבט", "בנימין", "ועלה", "כתיב", "וירד", "לא", "כתיב", "אמרי", "ש\"מ", "הכא", "הוא", "מקומו"]
def paragraph6 : List String := ["סבור", "למבנייה", "בעין", "עיטם", "דמדלי", "אמרי", "ניתתי", "ביה", "קליל", "כדכתיב", "(דברים", "לג,", "יב)", "ובין", "כתפיו", "שכן"]

def words : List String := paragraph5 ++ paragraph6
abbrev templeTerritory (goesUp goesDown : Bool) : Bool := goesUp && !goesDown
abbrev buildSite (highest lowered : Bool) : Bool := highest && lowered

theorem textualCase (u : Bool) :
    ((words.drop 15).take 5 = ["ועלה", "כתיב", "וירד", "לא", "כתיב"]) ∧
    (templeTerritory true false = true ∧ templeTerritory u true = false) := by
  refine ⟨by decide, ?_⟩
  cases u <;> decide

theorem consequence (l : Bool) :
    ((words.drop 25).take 5 = ["סבור", "למבנייה", "בעין", "עיטם", "דמדלי"]) ∧
    (buildSite true true = true ∧ buildSite true false = false ∧ buildSite false l = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

end Talmud.BenjaminsBorderGoesOnlyUp
