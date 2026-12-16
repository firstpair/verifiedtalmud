import VerifiedTalmud.Catalog
/-! 52b:1. Encode only the direction stated by this report. Without a remainder it excludes a requirement to express more blood. The two transmitters disagree about Rabbi Yishmael. The one conditional leaves the converse open. Further evidence would be needed to infer a requirement from the existence of a remainder. -/
namespace Talmud.TheRemainderConditionInTheIshmaelReports
open Catalog

def words : List String := ["ושאינו", "נשאר", "לא", "ימצה", "תרי", "תנאי", "ואליבא", "דר'", "ישמעאל"]

abbrev consistent111 (remains required : Bool) := remains || !required

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 7).take 2 = ["דר'", "ישמעאל"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["ושאינו", "נשאר", "לא", "ימצה"] ∧
     (words.drop 4).take 5 = ["תרי", "תנאי", "ואליבא", "דר'", "ישמעאל"]) ∧
    (consistent111 false r = true ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 4 = ["ושאינו", "נשאר", "לא", "ימצה"]) ∧
    (consistent111 true r = consistent111 true (!r) ∧ consistent111 true r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

end Talmud.TheRemainderConditionInTheIshmaelReports
