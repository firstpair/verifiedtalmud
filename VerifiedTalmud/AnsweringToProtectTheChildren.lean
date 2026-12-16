import VerifiedTalmud.Catalog
/-! 84a:4–5. The initial comparison is followed by two alternative reports appealing to strength and love. The stated exception addresses the risk that silence would cast doubt on the children’s lineage. -/
namespace Talmud.AnsweringToProtectTheChildren
open Catalog

def paragraph4 : List String := ["אמרה", "להו", "ההיא", "מטרוניתא", "בניכם", "אינם", "שלכם", "אמרו", "לה", "שלהן", "גדול", "משלנו", "כל", "שכן", "איכא", "דאמרי", "הכי", "אמרו", "לה", "(שופטים", "ח,", "כא)", "כי", "כאיש", "גבורתו", "איכא", "דאמרי", "הכי", "אמרו", "לה", "אהבה", "דוחקת", "את", "הבשר"]
def paragraph5 : List String := ["ולמה", "להו", "לאהדורי", "לה", "והא", "כתיב", "(משלי", "כו,", "ד)", "אל", "תען", "כסיל", "כאולתו", "שלא", "להוציא", "לעז", "על", "בניהם"]

def words : List String := paragraph4 ++ paragraph5
abbrev replies388 := ["comparison","strength","love"]
abbrev answer388 (risk : Bool) := if risk then some "protect lineage" else none

theorem textualCase  :
    ((words.drop 9).take 3 = ["שלהן", "גדול", "משלנו"] ∧
     (words.drop 22).take 3 = ["כי", "כאיש", "גבורתו"] ∧
     (words.drop 30).take 4 = ["אהבה", "דוחקת", "את", "הבשר"]) ∧
    (replies388.length = 3 ∧ replies388.drop 1 = ["strength","love"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (r : Bool) :
    ((words.drop 43).take 4 = ["אל", "תען", "כסיל", "כאולתו"] ∧
     (words.drop 47).take 5 = ["שלא", "להוציא", "לעז", "על", "בניהם"]) ∧
    (answer388 r = some "protect lineage" ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.AnsweringToProtectTheChildren
