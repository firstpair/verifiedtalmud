import VerifiedTalmud.Catalog
/-! 132a:2–3. Compare the recipient classes in the teachings of the schools of Ishmael and Eliezer ben Jacob. Under the inclusive reading, every recipient acceptable on the narrower reading remains eligible. -/
namespace Talmud.IshmaelPriestlyGiftScope
open Catalog

def paragraph2 : List String := ["דבי", "רבי", "ישמעאל", "תנא", "כהן", "ולא", "כהנת", "וילמוד", "סתום", "מן", "המפורש"]
def paragraph3 : List String := ["דבי", "ר'", "אליעזר", "בן", "יעקב", "תנא", "כהן", "ואפילו", "כהנת", "הוי", "מיעוט", "אחר", "מיעוט", "ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות"]

def words : List String := paragraph2 ++ paragraph3
abbrev narrowReading (priest _priestess : Bool) := priest
abbrev wideReading (priest priestess : Bool) := priest || priestess

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 2).take 1 = ["ישמעאל"]) else
  false

theorem textualCase (m f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 7 = ["דבי", "רבי", "ישמעאל", "תנא", "כהן", "ולא", "כהנת"] ∧
     (words.drop 17).take 3 = ["כהן", "ואפילו", "כהנת"]) ∧
    (narrowReading m f ≠ wideReading m f ↔ m = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

theorem consequence (m f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 24).take 6 = ["ואין", "מיעוט", "אחר", "מיעוט", "אלא", "לרבות"]) ∧
    (narrowReading m f = true → wideReading m f = true) := by
  refine ⟨by decide, ?_⟩
  cases m <;> cases f <;> decide

end Talmud.IshmaelPriestlyGiftScope
