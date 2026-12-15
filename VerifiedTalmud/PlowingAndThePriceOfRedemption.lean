import VerifiedTalmud.Catalog
/-! 30a:4–5. Partition fit years into cultivated and unused years. Include plowed but unsown years in the latter class. Compare the same redemption amount with and without a separate payment for the value added by plowing. -/
namespace Talmud.PlowingAndThePriceOfRedemption
open Catalog

def paragraph4 : List String := ["היתה", "שנת", "שדפון", "כו':", "השתא", "הובירה", "עולה", "לו", "נרה", "מיבעיא"]
def paragraph5 : List String := ["נרה", "איצטריך", "ליה", "סלקא", "דעתך", "אמינא", "אמרינן", "ליה", "הב", "ליה", "דמיה", "וליסק", "קמ\"ל:"]

def words : List String := paragraph4 ++ paragraph5
abbrev countedYears (fit unused : Nat) := fit - unused + unused
abbrev settlement (base gain : Nat) (repay : Bool) := base + if repay then gain else 0

theorem textualCase (f u : Nat) :
    ((words.drop 4).take 6 = ["השתא", "הובירה", "עולה", "לו", "נרה", "מיבעיא"]) ∧
    (u ≤ f → countedYears f u = f) := by
  refine ⟨by decide, ?_⟩
  unfold countedYears; omega

theorem consequence (b g : Nat) :
    ((words.drop 10).take 3 = ["נרה", "איצטריך", "ליה"] ∧
     (words.drop 18).take 5 = ["הב", "ליה", "דמיה", "וליסק", "קמ\"ל:"]) ∧
    (settlement b g false < settlement b g true ↔ 0 < g) := by
  refine ⟨by decide, ?_⟩
  simp [settlement]

end Talmud.PlowingAndThePriceOfRedemption
