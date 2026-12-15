import VerifiedTalmud.Catalog
/-! 74a:8–9. The first flag marks that the master stood trial, the second that the eye was injured first. Before trial the master is not yet liable, so the witnesses would owe the full value of the slave. The master had already stood trial and been found liable for the eye, so the plotting witnesses pay accordingly. -/
namespace Talmud.PlottingWitnessesAndTheSlavesEye
open Catalog

def paragraph8 : List String := ["ואי", "דלא", "עמד", "בדין", "אכתי", "דמי", "כוליה", "עבד", "לרב", "בעי", "שלומי", "ליה", "דאכתי", "גברא", "לא", "מיחייב"]
def paragraph9 : List String := ["אלא", "דעמד", "בדין"]

def words : List String := paragraph8 ++ paragraph9
abbrev masterLiable (stoodTrial eyeFirst : Bool) : Bool := stoodTrial && eyeFirst

theorem textualCase (e : Bool) :
    ((words.drop 0).take 4 = ["ואי", "דלא", "עמד", "בדין"]) ∧
    (masterLiable false e = false) := by
  refine ⟨by decide, ?_⟩
  cases e <;> decide

theorem consequence  :
    ((words.drop 16).take 3 = ["אלא", "דעמד", "בדין"]) ∧
    (masterLiable true true = true ∧ masterLiable true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PlottingWitnessesAndTheSlavesEye
