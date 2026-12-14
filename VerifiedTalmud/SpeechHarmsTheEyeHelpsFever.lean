import VerifiedTalmud.Catalog
/-! 41a:11. The first flag marks a patient with an aching eye, the second a patient with fever. Rav Yehuda says speech injures the eye and benefits fever; the two pure cases are modeled, and a patient with both is not addressed by his words. The first flag marks the healing effect of fever, the second that it is the agent of the Angel of Death. Rava says fever would be beneficial were it not the agent of death, so in fact it is not counted as beneficial. -/
namespace Talmud.SpeechHarmsTheEyeHelpsFever
open Catalog

def words : List String := ["משום", "דרב", "יהודה", "דאמר", "רב", "יהודה", "דיבורא", "קשיא", "לעינא", "ומעלי", "לאישתא", "אמר", "רבא", "האי", "אישתא", "אי", "לאו", "דפרוונקא", "דמלאכא", "דמותא", "מעלי"]

abbrev speechHarms (eyeAche fever : Bool) := eyeAche && !fever
abbrev feverBeneficial (heals agentOfDeath : Bool) := heals && !agentOfDeath

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 3).take 3 = ["דאמר", "רב", "יהודה"]) else
  if p = «rava» then decide ((words.drop 11).take 2 = ["אמר", "רבא"]) else
  false

theorem textualCase (e : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 6).take 5 = ["דיבורא", "קשיא", "לעינא", "ומעלי", "לאישתא"]) ∧
    (speechHarms true false = true ∧ speechHarms false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence (a : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rava» = true ∧
     (words.drop 15).take 6 = ["אי", "לאו", "דפרוונקא", "דמלאכא", "דמותא", "מעלי"]) ∧
    (feverBeneficial true true = false ∧ feverBeneficial true false = true ∧ feverBeneficial false a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.SpeechHarmsTheEyeHelpsFever
