import VerifiedTalmud.Catalog
/-! 26a:2–3. Modes: 0 money, 1 document, 2 possession, 3 pulling. Land is acquired by the first three. Movables are acquired only by pulling, unless they are acquired together with land. The first flag marks a claim about land, the second that it is joined to a claim about movables. No oath is taken about land alone, but land joined to movables is included in the oath. -/
namespace Talmud.LandAndMovablesModesOfAcquisition
open Catalog

def paragraph2 : List String := ["מתני׳", "נכסים", "שיש", "להם", "אחריות", "נקנין", "בכסף", "ובשטר", "ובחזקה", "שאין", "להם", "אחריות", "אין", "נקנין", "אלא", "במשיכה", "נכסים", "שאין", "להם", "אחריות", "נקנין", "עם", "נכסים", "שיש", "להם", "אחריות", "בכסף", "ובשטר", "ובחזקה"]
def paragraph3 : List String := ["וזוקקין", "את", "הנכסים", "שיש", "להם", "אחריות", "לישבע", "עליהן:"]

def words : List String := paragraph2 ++ paragraph3
abbrev acq (landed withLand : Bool) (m : Nat) : Bool := if landed || withLand then decide (m ≤ 2) else m == 3
abbrev sworn (isLand joined : Bool) : Bool := !isLand || joined

theorem textualCase  :
    ((words.drop 1).take 8 = ["נכסים", "שיש", "להם", "אחריות", "נקנין", "בכסף", "ובשטר", "ובחזקה"]) ∧
    (acq true false 1 = true ∧ acq false false 1 = false ∧ acq false false 3 = true ∧ acq false true 0 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l j : Bool) :
    ((words.drop 29).take 7 = ["וזוקקין", "את", "הנכסים", "שיש", "להם", "אחריות", "לישבע"]) ∧
    (sworn l j = false ↔ l = true ∧ j = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases j <;> decide

end Talmud.LandAndMovablesModesOfAcquisition
