import VerifiedTalmud.Catalog
/-! 44a:2. The first flag selects Rabbi Shimon’s view, the second oil prepared before Shabbat. Without his view, only prepared oil may be used. The flags are as before; Rabbi Shimon permits it in any case. Plain Rabbi Shimon in a baraita is taken as Rabbi Shimon bar Yoḥai. -/
namespace Talmud.LeftoverOilInTheLamp
open Catalog

def words : List String := ["אין", "ניאותין", "הימנו", "לפי", "שאינו", "מן", "המוכן:", "תנו", "רבנן", "מותר", "השמן", "שבנר", "ושבקערה", "אסור", "ורבי", "שמעון", "מתיר:"]

abbrev mayUseOil (shimonView prepared : Bool) := shimonView || prepared

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 14).take 3 = ["ורבי", "שמעון", "מתיר:"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 0).take 7 = ["אין", "ניאותין", "הימנו", "לפי", "שאינו", "מן", "המוכן:"]) ∧
    (mayUseOil false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     (words.drop 14).take 3 = ["ורבי", "שמעון", "מתיר:"]) ∧
    (mayUseOil true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.LeftoverOilInTheLamp
