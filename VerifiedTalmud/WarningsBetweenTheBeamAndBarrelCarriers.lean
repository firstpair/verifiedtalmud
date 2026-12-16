import VerifiedTalmud.Catalog
/-! 32a:1–2. An unannounced stop places liability on the leader. A warning restores the ordinary result. When the barrel leads, the beam carrier is liable unless the barrel carrier stops without warning. -/
namespace Talmud.WarningsBetweenTheBeamAndBarrelCarriers
open Catalog

def paragraph1 : List String := ["ואם", "עמד", "בעל", "קורה", "חייב", "ואם", "אמר", "לבעל", "חבית", "עמוד", "פטור"]
def paragraph2 : List String := ["היה", "בעל", "חבית", "ראשון", "ובעל", "קורה", "אחרון", "נשברה", "חבית", "בקורה", "חייב", "ואם", "עמד", "בעל", "חבית", "פטור", "ואם", "אמר", "לבעל", "קורה", "עמוד", "חייב", "וכן", "זה", "בא", "בנרו", "וזה", "בפשתנו:"]

def words : List String := paragraph1 ++ paragraph2
abbrev beam237 (beamFirst stopped warned : Bool) := if stopped && !warned then beamFirst else !beamFirst

theorem textualCase (s w : Bool) :
    ((words.drop 0).take 11 = ["ואם", "עמד", "בעל", "קורה", "חייב", "ואם", "אמר", "לבעל", "חבית", "עמוד", "פטור"]) ∧
    (beam237 true s w = true ↔ s = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

theorem consequence (s w : Bool) :
    ((words.drop 11).take 7 = ["היה", "בעל", "חבית", "ראשון", "ובעל", "קורה", "אחרון"] ∧
     (words.drop 22).take 11 = ["ואם", "עמד", "בעל", "חבית", "פטור", "ואם", "אמר", "לבעל", "קורה", "עמוד", "חייב"]) ∧
    (beam237 false s w = !beam237 true s w) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases w <;> decide

end Talmud.WarningsBetweenTheBeamAndBarrelCarriers
