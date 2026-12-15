import VerifiedTalmud.Catalog
/-! 31b:14. Hold all other conditions fixed and distinguish an intact tip, a split and complete severance. Take a mere split as a witness to damage short of complete severance. -/
namespace Talmud.ASeveredTipAndAMereSplit
open Catalog

def words : List String := ["נקטם", "ראשו:", "אמר", "רב", "הונא", "לא", "שנו", "אלא", "נקטם", "אבל", "נסדק", "כשר"]

inductive Tip where | intact | split | severed deriving DecidableEq
abbrev fit (t : Tip) := t ≠ .severed

def inPassage (p : Person) : Bool :=
  if p = «rav-huna» then decide ((words.drop 3).take 2 = ["רב", "הונא"]) else
  false

theorem textualCase (t : Tip) :
    (inPassage «rav-huna» = true ∧
     (words.drop 5).take 4 = ["לא", "שנו", "אלא", "נקטם"]) ∧
    (fit t ↔ t = .intact ∨ t = .split) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence  :
    (inPassage «rav-huna» = true ∧
     (words.drop 9).take 3 = ["אבל", "נסדק", "כשר"]) ∧
    (fit .split ∧ Tip.split ≠ .intact ∧ ¬ fit .severed) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ASeveredTipAndAMereSplit
