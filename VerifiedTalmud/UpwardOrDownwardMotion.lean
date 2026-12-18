import VerifiedTalmud.Catalog
/-! 38a:1. The flag says whether the motion was downward. Still no ransom. -/
namespace Talmud.UpwardOrDownwardMotion
open Catalog

def words : List String := ["הני", "מילי", "היכא", "דהרגו", "דרך", "עלייה", "שלא", "ניתנה", "שגגתו", "לכפרה", "אבל", "הרגו", "דרך", "ירידה", "דניתנה", "שגגתו", "לכפרה", "אימא", "נישקול", "ממונא", "מיניה", "וניפטריה", "קמ\"ל"]

abbrev ransom3005 (downward : Bool) : Bool := false

theorem textualCase  :
    ((words.drop 0).take 6 = ["הני", "מילי", "היכא", "דהרגו", "דרך", "עלייה"]) ∧
    (ransom3005 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    ((words.drop 17).take 6 = ["אימא", "נישקול", "ממונא", "מיניה", "וניפטריה", "קמ\"ל"]) ∧
    (ransom3005 true = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.UpwardOrDownwardMotion
