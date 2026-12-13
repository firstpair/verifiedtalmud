import VerifiedTalmud.Catalog
import VerifiedTalmud.PropheticText
/-! 17b:7–8. Separate time of reception from the textual support supplied later. Compare the wording of Zevachim 22b:3. -/
namespace Talmud.BeforeEzekiel
open Catalog

def words : List String := ["א\"ל", "רבינא", "לרב", "אשי", "הא", "מקמי", "דאתא", "יחזקאל", "מאן", "אמרה", "א\"ל", "וליטעמיך", "הא", "דאמר", "רב", "חסדא", "דבר", "זה", "מתורת", "משה", "לא", "למדנו", "ומדברי", "קבלה", "למדנו", "(יחזקאל", "מד,", "ט)", "כל", "בן", "נכר", "ערל", "לב", "וערל", "בשר", "לא", "יבוא", "אל", "מקדשי", "(לשרתני)"]

open PropheticText
def align (s : String) := if s = "יבוא" then "יבא" else s
theorem spelling : words.drop 28 ≠ clause.drop 20 ∧
    (words.drop 28).map align = (clause.drop 20).map align ∧ learnedHere «rav-chisda» «ezekiel» := by
  exact ⟨by decide,by decide,contrast.1⟩
def resolution (speaker prophet : Person) (received cited : Nat) :=
  speaker = «rav-ashi» ∧ prophet = «ezekiel» ∧ received < cited
theorem coexist (a b : Nat) (h : a < b) :
    resolution «rav-ashi» «ezekiel» a b ∧ learnedHere «rav-chisda» «ezekiel» ∧ ¬ learnedHere «rav-chisda» «moses» := by
  exact ⟨⟨rfl,rfl,h⟩,contrast.1,contrast.2.1⟩
theorem nonunique (b : Nat) (h : 2 ≤ b) : ∃ i j, i ≠ j ∧
    resolution «rav-ashi» «ezekiel» i b ∧ resolution «rav-ashi» «ezekiel» j b := by
  exact ⟨0,1,by decide,⟨rfl,rfl,by omega⟩,⟨rfl,rfl,by omega⟩⟩

end Talmud.BeforeEzekiel
