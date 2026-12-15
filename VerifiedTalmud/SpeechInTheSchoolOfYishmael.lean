import VerifiedTalmud.Catalog
/-! 27a:11. Compare the written form and the proposed homiletical reading by letter. Drop the initial conjunction and the differing letter. The homily associates the new reading with speech. -/
namespace Talmud.SpeechInTheSchoolOfYishmael
open Catalog

def words : List String := ["דבי", "ר'", "ישמעאל", "תנא", "ושחט", "אל", "תקרי", "ושחט", "אלא", "וסחט", "ממקום", "שסח", "חטהו"]

abbrev writtenForm := words[4]!
abbrev alternateForm := words[9]!

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yishmael-b-elisha» then decide ((words.drop 1).take 2 = ["ר'", "ישמעאל"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 0).take 10 = ["דבי", "ר'", "ישמעאל", "תנא", "ושחט", "אל", "תקרי", "ושחט", "אלא", "וסחט"]) ∧
    (writtenForm = "ושחט" ∧ alternateForm = "וסחט") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yishmael-b-elisha» = true ∧
     (words.drop 5).take 8 = ["אל", "תקרי", "ושחט", "אלא", "וסחט", "ממקום", "שסח", "חטהו"]) ∧
    (writtenForm.toList.drop 2 = alternateForm.toList.drop 2 ∧ writtenForm ≠ alternateForm) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SpeechInTheSchoolOfYishmael
