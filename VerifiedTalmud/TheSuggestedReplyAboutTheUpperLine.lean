import VerifiedTalmud.Catalog
/-! 10b:18. Take the upper placement for the sin offering as given. The question proposes that Rabbi Eliezer might put the guilt offering above as well. Matching locations eliminate this objection for either common height. The suggested reply is conditional. -/
namespace Talmud.TheSuggestedReplyAboutTheUpperLine
open Catalog

def words : List String := ["אמר", "מר", "אמר", "לו", "ר'", "יהושע", "לא", "אם", "אמרת", "לימא", "ליה", "רבי", "אליעזר", "אשם", "נמי", "דמו", "למעלה"]

abbrev distinguishes109 (sinAbove guiltAbove : Bool) := sinAbove != guiltAbove

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 4).take 2 = ["ר'", "יהושע"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 11).take 2 = ["רבי", "אליעזר"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 2).take 7 = ["אמר", "לו", "ר'", "יהושע", "לא", "אם", "אמרת"] ∧
     (words.drop 9).take 8 = ["לימא", "ליה", "רבי", "אליעזר", "אשם", "נמי", "דמו", "למעלה"]) ∧
    (distinguishes109 true g = true ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     (words.drop 9).take 8 = ["לימא", "ליה", "רבי", "אליעזר", "אשם", "נמי", "דמו", "למעלה"]) ∧
    (distinguishes109 h h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.TheSuggestedReplyAboutTheUpperLine
