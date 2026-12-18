import VerifiedTalmud.Catalog
/-! 35a:1. The flag says whether tree and fruit taste alike. The etrog. -/
namespace Talmud.TreeAndFruitTasteAlike
open Catalog

def words : List String := ["גמ׳", "ת\"ר", "(ויקרא", "כג,", "מ)", "פרי", "עץ", "הדר", "עץ", "שטעם", "עצו", "ופריו", "שוה", "הוי", "אומר", "זה", "אתרוג"]

abbrev etrog2696 (sameTaste : Bool) : Bool := sameTaste

theorem textualCase  :
    ((words.drop 5).take 8 = ["פרי", "עץ", "הדר", "עץ", "שטעם", "עצו", "ופריו", "שוה"]) ∧
    (etrog2696 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 13).take 4 = ["הוי", "אומר", "זה", "אתרוג"]) ∧
    (etrog2696 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TreeAndFruitTasteAlike
