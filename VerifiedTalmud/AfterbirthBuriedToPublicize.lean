import VerifiedTalmud.Catalog
/-! 27b:11. It does not impart impurity by touch or carrying. Flags: it defiles; burial publicizes the exemption. To publicize that the animal is exempt from the firstborn, whatever its impurity. -/
namespace Talmud.AfterbirthBuriedToPublicize
open Catalog

def words : List String := ["ותני", "רבי", "חייא", "עלה", "אינה", "מטמאה", "לא", "במגע", "ולא", "במשא", "ומאחר", "שאינה", "מטמאה", "לא", "במגע", "ולא", "במשא", "אמאי", "תקבר", "כדי", "לפרסמה", "שהיא", "פטורה", "מן", "הבכורה"]

abbrev buried (defiles publicizeExemption : Bool) := defiles || publicizeExemption

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 0).take 3 = ["ותני", "רבי", "חייא"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 0).take 10 = ["ותני", "רבי", "חייא", "עלה", "אינה", "מטמאה", "לא", "במגע", "ולא", "במשא"]) ∧
    (buried false p = p) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (d : Bool) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 19).take 6 = ["כדי", "לפרסמה", "שהיא", "פטורה", "מן", "הבכורה"]) ∧
    (buried d true = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AfterbirthBuriedToPublicize
