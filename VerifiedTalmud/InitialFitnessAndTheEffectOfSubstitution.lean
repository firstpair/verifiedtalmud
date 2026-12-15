import VerifiedTalmud.Catalog
/-! 14b:14. For the cases considered, contrast fitness at consecration followed by a blemish with impairment from the outset. Distinguish effect from permission to substitute. The inference concerns initial fitness. For an initially fit animal the effect persists despite a later blemish. -/
namespace Talmud.InitialFitnessAndTheEffectOfSubstitution
open Catalog

def words : List String := ["ואין", "עושין", "תמורה:", "מאי", "טעמא", "דאמר", "קרא", "לא", "יחליפנו", "ולא", "ימיר", "וגו'", "השתא", "רע", "בטוב", "אמרת", "לא", "טוב", "ברע", "מיבעיא", "אלא", "טוב", "מעיקרו", "עושה", "תמורה", "רע", "מעיקרו", "אין", "עושה", "תמורה:"]

inductive History77 where
  | prior | subsequent | sound
  deriving DecidableEq
abbrev history77 (f b : Bool) := if !f then History77.prior else if b then .subsequent else .sound
abbrev takesEffect77 (f b : Bool) := decide (history77 f b ≠ .prior)

theorem textualCase (f : Bool) :
    ((words.drop 21).take 9 = ["טוב", "מעיקרו", "עושה", "תמורה", "רע", "מעיקרו", "אין", "עושה", "תמורה:"]) ∧
    (takesEffect77 f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (b : Bool) :
    ((words.drop 7).take 4 = ["לא", "יחליפנו", "ולא", "ימיר"] ∧
     (words.drop 20).take 5 = ["אלא", "טוב", "מעיקרו", "עושה", "תמורה"]) ∧
    (takesEffect77 true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

end Talmud.InitialFitnessAndTheEffectOfSubstitution
