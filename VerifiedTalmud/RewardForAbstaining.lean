import VerifiedTalmud.Catalog
/-! 39b:15. The flags record performing a commandment and escaping a transgression that came to hand. The questioner, Rav Tovi bar Rav Kisna, is not modeled. Sitting idle without any temptation is the one case left without reward in this model. -/
namespace Talmud.RewardForAbstaining
open Catalog

def words : List String := ["רמי", "רב", "טובי", "בר", "רב", "קיסנא", "לרבא", "תנן", "כל", "העושה", "מצוה", "אחת", "מטיבין", "לו", "עשה", "אין", "לא", "עשה", "לא", "ורמינהי", "ישב", "ולא", "עבר", "עבירה", "נותנים", "לו", "שכר", "כעושה", "מצוה", "אמר", "ליה", "התם", "כגון", "שבא", "דבר", "עבירה", "לידו", "וניצול", "הימנה"]

abbrev credited (acted tempted : Bool) := acted || tempted

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 6).take 1 = ["לרבא"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 31).take 8 = ["התם", "כגון", "שבא", "דבר", "עבירה", "לידו", "וניצול", "הימנה"]) ∧
    (credited false t = true ↔ t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a t : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 20).take 9 = ["ישב", "ולא", "עבר", "עבירה", "נותנים", "לו", "שכר", "כעושה", "מצוה"]) ∧
    (credited a t = false ↔ a = false ∧ t = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases t <;> decide

end Talmud.RewardForAbstaining
