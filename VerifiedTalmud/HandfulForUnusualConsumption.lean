import VerifiedTalmud.Catalog
/-! 17a:16–17. The first tanna rules it fit when the intent concerns an item not normally consumed in that way (the dissenting ר"א is left unnamed). It is also fit when the intent is for less than an olive-bulk. The first flag marks a usual item, the second less than an olive-bulk. Intent to eat half an olive-bulk and burn half an olive-bulk leaves it fit, because eating and burning do not combine. The model counts halves of the two different kinds, and the offering stays fit since less than an olive-bulk of each was intended. -/
namespace Talmud.HandfulForUnusualConsumption
open Catalog

def paragraph16 : List String := ["מתני׳", "הקומץ", "את", "המנחה", "לאכול", "דבר", "שאין", "דרכו", "לאכול", "ולהקטיר", "דבר", "שאין", "דרכו", "להקטיר", "כשר", "ר\"א", "פוסל"]
def paragraph17 : List String := ["לאכול", "דבר", "שדרכו", "לאכול", "ולהקטיר", "דבר", "שדרכו", "להקטיר", "פחות", "מכזית", "כשר", "לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר", "שאין", "אכילה", "והקטרה", "מצטרפין:"]

def words : List String := paragraph16 ++ paragraph17
abbrev fitByTanna (usual lessThanOlive : Bool) : Bool := !usual || lessThanOlive
abbrev combine (eatHalf burnHalf : Bool) : Nat := (if eatHalf then 1 else 0) + (if burnHalf then 1 else 0)

theorem textualCase (s : Bool) :
    ((words.drop 5).take 10 = ["דבר", "שאין", "דרכו", "לאכול", "ולהקטיר", "דבר", "שאין", "דרכו", "להקטיר", "כשר"]) ∧
    (fitByTanna false s = true ∧ fitByTanna true s = s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence  :
    ((words.drop 28).take 11 = ["לאכול", "כחצי", "זית", "ולהקטיר", "כחצי", "זית", "כשר", "שאין", "אכילה", "והקטרה", "מצטרפין:"]) ∧
    (combine true true = 2 ∧ combine true false = 1 ∧ fitByTanna true true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.HandfulForUnusualConsumption
