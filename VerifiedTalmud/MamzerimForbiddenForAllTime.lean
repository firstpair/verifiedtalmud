import VerifiedTalmud.Catalog
/-! 78b:5. The first flag says the person is a mamzer or Gibeonite, the second that the person is male; both men and women are barred. The number is the generation; their prohibition is eternal. -/
namespace Talmud.MamzerimForbiddenForAllTime
open Catalog

def words : List String := ["מתני׳", "ממזרין", "ונתינין", "אסורין", "ואיסורן", "איסור", "עולם", "אחד", "זכרים", "ואחד", "נקבות:"]

abbrev barredFromCongregation (mamzer male : Bool) : Bool := mamzer
abbrev barredInGeneration (g : Nat) : Bool := true

theorem textualCase (a : Bool) :
    ((words.drop 7).take 3 = ["אחד", "זכרים", "ואחד"]) ∧
    (barredFromCongregation true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (g : Nat) :
    ((words.drop 4).take 3 = ["ואיסורן", "איסור", "עולם"]) ∧
    (barredInGeneration g = true) := by
  refine ⟨by decide, ?_⟩
  simp [barredInGeneration]

end Talmud.MamzerimForbiddenForAllTime
