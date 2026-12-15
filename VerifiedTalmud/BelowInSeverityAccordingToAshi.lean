import VerifiedTalmud.Catalog
/-! 75b:8. Use increasing ordinal ranks for severity alone. Rav Ashi retains the wording by changing the axis of comparison. Model the mother-in-law at an arbitrary positive rank one step above her mother. The step encodes order only. -/
namespace Talmud.BelowInSeverityAccordingToAshi
open Catalog

def words : List String := ["רב", "אשי", "אמר", "לעולם", "כדקתני", "ומאי", "למטה", "למטה", "באיסור"]

abbrev belowInLaw (candidate reference : Nat) : Prop := candidate < reference

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 0).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase (a b : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 9 = ["רב", "אשי", "אמר", "לעולם", "כדקתני", "ומאי", "למטה", "למטה", "באיסור"]) ∧
    (belowInLaw a b → ¬ belowInLaw b a) := by
  refine ⟨by decide, ?_⟩
  unfold belowInLaw; omega

theorem consequence (n : Nat) :
    (inPassage «rav-ashi» = true ∧
     (words.drop 7).take 2 = ["למטה", "באיסור"]) ∧
    (belowInLaw n (n+1) ∧ ¬ belowInLaw (n+1) n) := by
  refine ⟨by decide, ?_⟩
  unfold belowInLaw; omega

end Talmud.BelowInSeverityAccordingToAshi
