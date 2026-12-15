import VerifiedTalmud.Catalog
/-! 83b:8–9. The first flag marks sciatic nerves that were identified and then mixed together, the second the fat of the sciatic nerve that custom forbids. On Rav Ika bar Ḥinnana’s answer the mixed nerves are burned whatever the second flag. Rav Ika bar Ḥinnana is left unnamed: the catalog has only Rav Ika bar Ḥanina, and the identification is not certain. The fat is permitted by Torah law but Israel treats it as forbidden, so it may neither be eaten nor simply discarded and is burned; without either reason the model requires no burning. -/
namespace Talmud.FatOfTheSciaticNerveIsBurned
open Catalog

def paragraph8 : List String := ["א\"ר", "איקא", "בר", "חיננא", "כגון", "שהוכרו", "ולבסוף", "נתערבו"]
def paragraph9 : List String := ["רב", "אשי", "אמר", "לא", "נצרכא", "אלא", "לשמנו", "דגיד", "הנשה", "דתניא", "שמנו", "מותר", "וישראל", "קדושים", "הם", "ונוהגין", "בו", "איסור"]

def words : List String := paragraph8 ++ paragraph9
abbrev burnedOn16th (knownThenMixed customForbiddenFat : Bool) : Bool := knownThenMixed || customForbiddenFat

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 8).take 3 = ["רב", "אשי", "אמר"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 4).take 4 = ["כגון", "שהוכרו", "ולבסוף", "נתערבו"]) ∧
    (burnedOn16th true f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (m : Bool) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 18).take 8 = ["שמנו", "מותר", "וישראל", "קדושים", "הם", "ונוהגין", "בו", "איסור"]) ∧
    (burnedOn16th m true = true ∧ burnedOn16th false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.FatOfTheSciaticNerveIsBurned
