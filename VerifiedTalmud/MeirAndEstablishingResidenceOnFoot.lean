import VerifiedTalmud.Catalog
/-! 49b:9. Assume an otherwise valid eruv by bread or by personal presence. Rabbi Meir and Rabbi Yehuda differ about success precisely for a well-off person present on foot without a bread arrangement. For the well-off person under Rabbi Yehuda, adding a bread arrangement changes feasibility exactly when the person does not go out in person. -/
namespace Talmud.MeirAndEstablishingResidenceOnFoot
open Catalog

def words : List String := ["וזו", "היא", "שאמרו", "העני", "מערב", "ברגליו", "אמר", "ר\"מ", "אנו", "אין", "לנו", "אלא", "עני", "רבי", "יהודה", "אומר", "אחד", "עני", "ואחד", "עשיר", "לא", "אמרו", "מערבין", "בפת", "אלא", "להקל", "על", "העשיר", "שלא", "יצא", "ויערב", "ברגליו:"]

def viable (poor walked bread inclusive : Bool) := bread || (walked && (poor || inclusive))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 7).take 1 = ["ר\"מ"]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 13).take 2 = ["רבי", "יהודה"]) else
  false

theorem textualCase (p w b : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 8).take 5 = ["אנו", "אין", "לנו", "אלא", "עני"] ∧
     (words.drop 16).take 4 = ["אחד", "עני", "ואחד", "עשיר"] ∧
     (words.drop 25).take 3 = ["להקל", "על", "העשיר"]) ∧
    (viable p w b false ≠ viable p w b true ↔ p = false ∧ w = true ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases w <;> cases b <;> decide

theorem consequence (w : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 20).take 8 = ["לא", "אמרו", "מערבין", "בפת", "אלא", "להקל", "על", "העשיר"] ∧
     (words.drop 28).take 4 = ["שלא", "יצא", "ויערב", "ברגליו:"]) ∧
    (viable false w true true ≠ viable false w false true ↔ w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

end Talmud.MeirAndEstablishingResidenceOnFoot
