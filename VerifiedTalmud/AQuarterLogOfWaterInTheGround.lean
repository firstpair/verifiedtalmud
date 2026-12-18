import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 17b:7. For water in the case under discussion measure a log in four equal groups of units. This is a comparison of volumes alone. Hold the other premises of the ritual classification fixed. -/
namespace Talmud.AQuarterLogOfWaterInTheGround
open Catalog

def words : List String := ["ומים", "נמי", "לא", "אמרן", "אלא", "דהוי", "רביעית", "דחזי", "להטביל", "ביה", "מחטין", "וצינורות", "אבל", "לא", "הוי", "רביעית", "טמאין:"]

abbrev enough62 (volume perLog : Nat) := perLog ≤ 4*volume

def attribution6 : List String := ["אמר", "רב", "פפא", "הא", "דאמרת", "בקרקע", "טהורין", "לא", "שנו", "אלא", "מים", "אבל", "דם", "לא"]

def participant (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((attribution6.drop 1).take 2 = ["רב", "פפא"]) else
  false

theorem textualCase (v u : Nat) :
    (participant «rav-pappa» = true) ∧
    (((words.drop 4).take 8 = ["אלא", "דהוי", "רביעית", "דחזי", "להטביל", "ביה", "מחטין", "וצינורות"]) ∧
    (enough62 v (4*u) ↔ u ≤ v)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold enough62
  omega

theorem consequence (v u : Nat) :
    (participant «rav-pappa» = true) ∧
    (((words.drop 12).take 5 = ["אבל", "לא", "הוי", "רביעית", "טמאין:"]) ∧
    ((¬ enough62 v (4*u) ∧ enough62 (v+1) (4*u)) ↔ v+1 = u)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold enough62
  omega

end Talmud.AQuarterLogOfWaterInTheGround
