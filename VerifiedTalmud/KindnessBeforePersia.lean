import VerifiedTalmud.Catalog
/-! 11a:1. God did not abandon us. In the time of Haman. -/
namespace Talmud.KindnessBeforePersia
open Catalog

def words : List String := ["(עזרא", "ט,", "ט)", "כי", "עבדים", "אנחנו", "ובעבדותנו", "לא", "עזבנו", "אלהינו", "ויט", "עלינו", "חסד", "לפני", "מלכי", "פרס", "אימתי", "בזמן", "המן"]

abbrev era3648 : String := "Haman"

def inPassage (p : Person) : Bool :=
  if p = «haman» then decide ((words.drop 17).take 2 = ["בזמן", "המן"]) else
  false

theorem textualCase  :
    (inPassage «haman» = true ∧
     (words.drop 3).take 7 = ["כי", "עבדים", "אנחנו", "ובעבדותנו", "לא", "עזבנו", "אלהינו"]) ∧
    (era3648 = "Haman") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «haman» = true ∧
     (words.drop 16).take 3 = ["אימתי", "בזמן", "המן"]) ∧
    (era3648 = "Haman") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.KindnessBeforePersia
