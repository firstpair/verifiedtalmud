import VerifiedTalmud.Catalog
import VerifiedTalmud.FestivalDispute
/-! 33b:9. Rabbi Zeira corrects the report in Rabbi Yoḥanan’s name about Rabbi Eliezer, as identified in the dialogue at 33b:3 and the aligned translation. Use the earlier argument that a formal ruling would imply dispute. Hold the reported preference fixed. When the statement is a preference, dispute remains undecided. The correction does not establish unanimity. -/
namespace Talmud.ZeiraCorrectsTheForceOfTheReport
open Catalog

def words : List String := ["אמר", "ליה", "לאו", "הלכה", "אתמר", "אלא", "מטין", "אתמר"]

abbrev report1488 := Talmud.FestivalDispute.reading «rabbi-yochanan-b-napacha»

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 2 = ["אמר", "ליה"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 2).take 6 = ["לאו", "הלכה", "אתמר", "אלא", "מטין", "אתמר"]) else
  false

theorem textualCase (d : Prop) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 2).take 6 = ["לאו", "הלכה", "אתמר", "אלא", "מטין", "אתמר"]) ∧
    (report1488 False d True ∧ (report1488 True d True ↔ d)) := by
  refine ⟨by decide, ?_⟩
  simp [report1488,Talmud.FestivalDispute.reading]

theorem consequence (s : Prop) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 5).take 3 = ["אלא", "מטין", "אתמר"]) ∧
    ((report1488 False True s ∧ report1488 False False s) ↔ s) := by
  refine ⟨by decide, ?_⟩
  simp [report1488,Talmud.FestivalDispute.reading]

end Talmud.ZeiraCorrectsTheForceOfTheReport
