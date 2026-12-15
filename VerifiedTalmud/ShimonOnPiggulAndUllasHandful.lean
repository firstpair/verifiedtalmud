import VerifiedTalmud.Catalog
/-! 43a:4–5. The first flag marks Rabbi Shimon’s view, the second blood presented on the outer altar. Only such offerings are subject to piggul on his view. ר' שמעון in the mishna is Rabbi Shimon bar Yoḥai. The first flag marks a handful brought onto the altar, the second that the altar accepts it. Once on the altar its piggul status leaves it. -/
namespace Talmud.ShimonOnPiggulAndUllasHandful
open Catalog

def paragraph4 : List String := ["ר'", "שמעון", "אומר", "כל", "שאינו", "על", "המזבח", "החיצון", "כשלמים", "אין", "חייבין", "עליו", "משום", "פיגול:"]
def paragraph5 : List String := ["גמ׳", "אמר", "עולא", "קומץ", "פיגול", "שהעלו", "על", "גבי", "המזבח", "פקע", "פיגולו", "ממנו", "אם", "אחרים", "מביא", "לידי", "פיגול", "הוא", "עצמו", "לא", "כל", "שכן", "מאי", "קאמר", "הכי", "קאמר", "אם", "אינו", "מתקבל", "היאך", "מביא", "אחרים", "לידי", "פיגול"]

def words : List String := paragraph4 ++ paragraph5
abbrev piggulLiable (shimonView outerAltar : Bool) : Bool := !shimonView || outerAltar
abbrev stillPiggul (onAltar accepted : Bool) : Bool := !(onAltar && accepted)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 0).take 3 = ["ר'", "שמעון", "אומר"]) else
  if p = «ulla» then decide ((words.drop 15).take 2 = ["אמר", "עולא"]) else
  false

theorem textualCase (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 3).take 11 = ["כל", "שאינו", "על", "המזבח", "החיצון", "כשלמים", "אין", "חייבין", "עליו", "משום", "פיגול:"]) ∧
    (piggulLiable true o = o) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

theorem consequence (a : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 17).take 9 = ["קומץ", "פיגול", "שהעלו", "על", "גבי", "המזבח", "פקע", "פיגולו", "ממנו"]) ∧
    (stillPiggul true a = !a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.ShimonOnPiggulAndUllasHandful
