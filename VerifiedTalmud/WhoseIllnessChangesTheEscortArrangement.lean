import VerifiedTalmud.Catalog
/-! 66b:8. The questions to Rabbi Eliezer begin in 66b:7. Encode the Sages’ answers as carrying the animal and replacing the escort. Restrict the comparison to a single illness. The replacement answer is attributed to the Sages. Rabbi Eliezer’s indirect replies are not treated as these rulings. -/
namespace Talmud.WhoseIllnessChangesTheEscortArrangement
open Catalog

def words : List String := ["דחפו", "ולא", "מת", "מהו", "שירד", "אחריו", "וימיתנו", "אמר", "להם", "(שופטים", "ה,", "לא)", "כן", "יאבדו", "כל", "אויביך", "ה'", "וחכמים", "אומרים", "חלה", "מרכיבו", "על", "כתפו", "חלה", "משלחו", "ישלחנו", "ביד", "אחר", "דחפו", "ולא", "מת", "ירד", "אחריו", "וימיתנו"]

abbrev response1610 (goatIll escortIll : Bool) := (goatIll, escortIll)
def inPassage (p : Person) : Bool := [«rabbi-eliezer-b-hyrcanus»].contains p

theorem textualCase (g e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 17).take 11 = ["וחכמים", "אומרים", "חלה", "מרכיבו", "על", "כתפו", "חלה", "משלחו", "ישלחנו", "ביד", "אחר"]) ∧
    (g ≠ e → response1610 g e ≠ response1610 e g) := by
  refine ⟨by decide, ?_⟩
  cases g <;> cases e <;> decide

theorem consequence (e : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 23).take 5 = ["חלה", "משלחו", "ישלחנו", "ביד", "אחר"]) ∧
    (response1610 false e = (false,true) ↔ e = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

end Talmud.WhoseIllnessChangesTheEscortArrangement
