import VerifiedTalmud.Catalog
/-! 103b:3. The flag records a priestly right to the flesh. The burnt offering is the case without that right, and the inference extends the right to the hide to the other case. The conclusion holds in both cases. The passage may still test the inference. -/
namespace Talmud.HideFromLesserRight
open Catalog

def words : List String := ["רבי", "ישמעאל", "אומר", "עור", "העולה", "אין", "לי", "אלא", "העולה", "עורות", "קדשי", "קדשים", "מנין", "ודין", "הוא", "ומה", "עולה", "שלא", "זכו", "בבשרה", "זכו", "בעורה", "קדשי", "קדשים", "שזכו", "בבשרן", "אינו", "דין", "שזכו", "בעורן"]

abbrev hideRight (_fleshRight : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 0).take 3 = ["רבי", "ישמעאל", "אומר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 15).take 7 = ["ומה", "עולה", "שלא", "זכו", "בבשרה", "זכו", "בעורה"]) ∧
    (hideRight false = true ∧ hideRight f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 22).take 8 = ["קדשי", "קדשים", "שזכו", "בבשרן", "אינו", "דין", "שזכו", "בעורן"]) ∧
    (hideRight a = hideRight b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.HideFromLesserRight
