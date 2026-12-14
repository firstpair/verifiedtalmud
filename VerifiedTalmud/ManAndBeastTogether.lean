import VerifiedTalmud.Catalog
/-! 5b:5. The flags record that a verse mentions man and that it mentions beast. The reply distinguishes the verse naming both. Rav’s interpretation is attached to the verse that names both. -/
namespace Talmud.ManAndBeastTogether
open Catalog

def words : List String := ["וכל", "היכא", "דכתיב", "בהמה", "גריעותא", "היא", "והכתיב", "(תהלים", "לו,", "ז)", "אדם", "ובהמה", "תושיע", "ה'", "ואמר", "רב", "יהודה", "אמר", "רב", "אלו", "בני", "אדם", "שהן", "ערומין", "בדעת", "ומשימין", "עצמן", "כבהמה", "התם", "כתיב", "אדם", "ובהמה", "הכא", "בהמה", "לחודיה", "כתיב"]

abbrev praise (man beast : Bool) := man && beast

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 16).take 1 = ["יהודה"]) else
  if p = «rav» then decide ((words.drop 17).take 3 = ["אמר", "רב", "אלו"]) else
  false

theorem textualCase (m b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 28).take 8 = ["התם", "כתיב", "אדם", "ובהמה", "הכא", "בהמה", "לחודיה", "כתיב"]) ∧
    (praise m b = true ↔ m = true ∧ b = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases b <;> decide

theorem consequence (b : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     (words.drop 19).take 9 = ["אלו", "בני", "אדם", "שהן", "ערומין", "בדעת", "ומשימין", "עצמן", "כבהמה"]) ∧
    (praise false b = false) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.ManAndBeastTogether
