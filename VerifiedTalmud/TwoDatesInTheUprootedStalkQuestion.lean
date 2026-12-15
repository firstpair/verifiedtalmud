import VerifiedTalmud.Catalog
/-! 55a:8. Read the fourteenth in the question and the thirteenth in the weeding example. The force of the inference is left to the ensuing discussion. Fix accidental uprooting on the thirteenth. Contrast muddy and dry sites only. -/
namespace Talmud.TwoDatesInTheUprootedStalkQuestion
open Catalog

def words : List String := ["וסבר", "ר'", "יהודה", "ארבעה", "עשר", "מותר", "בעשיית", "מלאכה", "והתניא", "ר'", "יהודה", "אומר", "המנכש", "בשלשה", "עשר", "ונעקרה", "בידו", "שותלה", "במקום", "הטיט", "ואין", "שותלה", "במקום", "הגריד"]

abbrev questionedDate := (words.drop 3).take 2
abbrev citedDate := (words.drop 13).take 2
abbrev mayReplant (muddy : Bool) := muddy

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 1).take 2 = ["ר'", "יהודה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 0).take 8 = ["וסבר", "ר'", "יהודה", "ארבעה", "עשר", "מותר", "בעשיית", "מלאכה"] ∧
     (words.drop 12).take 3 = ["המנכש", "בשלשה", "עשר"]) ∧
    (questionedDate = ["ארבעה","עשר"] ∧ citedDate = ["בשלשה","עשר"] ∧ questionedDate ≠ citedDate) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 17).take 7 = ["שותלה", "במקום", "הטיט", "ואין", "שותלה", "במקום", "הגריד"]) ∧
    (mayReplant m ≠ mayReplant (!m)) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.TwoDatesInTheUprootedStalkQuestion
