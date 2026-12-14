import VerifiedTalmud.Catalog
/-! 24a:10. Model the stage after the initial prayer as false and the stage after discouragement as true. This is narrative order, not causation. Among the two reported stages, a dry stage followed by a wet one fixes their order around the comparison. -/
namespace Talmud.RainAfterDiscouragement
open Catalog

def words : List String := ["ר'", "יהודה", "נשיאה", "גזר", "תעניתא", "בעי", "רחמי", "ולא", "אתא", "מיטרא", "אמר", "כמה", "איכא", "משמואל", "הרמתי", "ליהודה", "בן", "גמליאל", "אוי", "לו", "לדור", "שכן", "נתקע", "אוי", "לו", "למי", "שעלתה", "בימיו", "כך", "חלש", "דעתיה", "ואתא", "מיטרא"]

abbrev rainy (after : Bool) := after

def inPassage (p : Person) : Bool :=
  if p = «samuel-(prophet)» then decide ((words.drop 13).take 1 = ["משמואל"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «samuel-(prophet)» = true ∧
     (words.drop 5).take 5 = ["בעי", "רחמי", "ולא", "אתא", "מיטרא"] ∧
     (words.drop 29).take 4 = ["חלש", "דעתיה", "ואתא", "מיטרא"]) ∧
    (rainy a ≠ rainy b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «samuel-(prophet)» = true ∧
     (words.drop 11).take 7 = ["כמה", "איכא", "משמואל", "הרמתי", "ליהודה", "בן", "גמליאל"]) ∧
    ((rainy a = false ∧ rainy b = true) ↔ (a = false ∧ b = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.RainAfterDiscouragement
