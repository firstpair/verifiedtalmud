import VerifiedTalmud.Catalog
/-! 101a:15–16. Model Rabbi Yohanan’s incentive in comparable net costs over a common horizon. Holding all other terms fixed, add the penalty to sharecropping. Illustrate the explanation on which Rabbi Yirmeya comments. The text sets no numerical fine here. -/
namespace Talmud.IncentiveToBuyTheAncestralField
open Catalog

def paragraph15 : List String := ["ולדידיה", "מ\"ט", "קנסוה", "רבנן", "אמר", "ר'", "יוחנן", "כדי", "שתהא", "ברה", "בידו"]
def paragraph16 : List String := ["אמר", "רבי", "ירמיה", "כגון", "דא", "צריכא", "רבה"]

def words : List String := paragraph15 ++ paragraph16
abbrev preferPurchase (buy share penalty : Nat) := buy < share + penalty

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 4).take 3 = ["אמר", "ר'", "יוחנן"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 11).take 3 = ["אמר", "רבי", "ירמיה"]) else
  false

theorem textualCase (share buy p : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 2).take 2 = ["קנסוה", "רבנן"] ∧
     (words.drop 7).take 4 = ["כדי", "שתהא", "ברה", "בידו"]) ∧
    (share ≤ buy → (preferPurchase buy share p ↔ buy - share < p)) := by
  refine ⟨by decide, ?_⟩
  unfold preferPurchase; omega

theorem consequence (buy share : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 7).take 4 = ["כדי", "שתהא", "ברה", "בידו"] ∧
     (words.drop 14).take 4 = ["כגון", "דא", "צריכא", "רבה"]) ∧
    (share ≤ buy → preferPurchase buy share (buy - share + 1) ∧ ¬ preferPurchase buy share (buy - share)) := by
  refine ⟨by decide, ?_⟩
  unfold preferPurchase; omega

end Talmud.IncentiveToBuyTheAncestralField
