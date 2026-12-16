import VerifiedTalmud.Catalog
/-! 76b:22. Abaye describes agreement on the wording once the sun emerges. As explained on 77a the effective time would fall after death. The test considers distinct times and only the requirement that the divorce take effect during life. -/
namespace Talmud.TheSunriseAsEffectiveTime
open Catalog

def words : List String := ["אמר", "אביי", "הכל", "מודים", "היכא", "דאמר", "לכשתצא", "חמה", "מנרתיקה"]

abbrev sunrise188 (rise death : Nat) := rise < death

def inPassage (p : Person) : Bool :=
  if p = «abaye» then decide ((words.drop 1).take 1 = ["אביי"]) else
  false

theorem textualCase (r d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 0).take 9 = ["אמר", "אביי", "הכל", "מודים", "היכא", "דאמר", "לכשתצא", "חמה", "מנרתיקה"]) ∧
    (d < r → ¬ sunrise188 r d) := by
  refine ⟨by decide, ?_⟩
  unfold sunrise188
  omega

theorem consequence (r d : Nat) :
    (inPassage «abaye» = true ∧
     (words.drop 6).take 3 = ["לכשתצא", "חמה", "מנרתיקה"]) ∧
    (r ≠ d → (sunrise188 r d ↔ ¬ d < r)) := by
  refine ⟨by decide, ?_⟩
  unfold sunrise188
  omega

end Talmud.TheSunriseAsEffectiveTime
