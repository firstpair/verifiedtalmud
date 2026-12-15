import VerifiedTalmud.Catalog
/-! 68a:1. The first flag marks a betrothed maiden, the others nullification by father and by husband. For her both together nullify her vows. Same flags. The question assumes the joint rule is already derived; for a married woman the husband alone acts. -/
namespace Talmud.FatherAndHusbandOfTheBetrothedGirl
open Catalog

def words : List String := ["דבי", "רבי", "ישמעאל", "תנא", "(במדבר", "ל,", "יז)", "בין", "איש", "לאשתו", "בין", "אב", "לבתו", "מכאן", "לנערה", "המאורסה", "שאביה", "ובעלה", "מפירין", "נדריה", "ולתנא", "דבי", "ר'", "ישמעאל", "אם", "היו", "תהיה", "לאיש", "מאי", "עביד", "ליה"]

abbrev bothNullify (betrothedMaiden : Bool) (fatherActs husbandActs : Bool) : Bool := if betrothedMaiden then fatherActs && husbandActs else husbandActs

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 4 = ["דבי", "רבי", "ישמעאל", "תנא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 7).take 13 = ["בין", "איש", "לאשתו", "בין", "אב", "לבתו", "מכאן", "לנערה", "המאורסה", "שאביה", "ובעלה", "מפירין", "נדריה"]) ∧
    (bothNullify true f true = f) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (f h : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 7 = ["אם", "היו", "תהיה", "לאיש", "מאי", "עביד", "ליה"]) ∧
    (bothNullify false f h = h) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases h <;> decide

end Talmud.FatherAndHusbandOfTheBetrothedGirl
