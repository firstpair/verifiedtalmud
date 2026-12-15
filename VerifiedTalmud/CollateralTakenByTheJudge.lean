import VerifiedTalmud.Catalog
/-! 33b:3–4. The flags mark that the winning party held collateral and that the judge took it from him. Ravina’s case is a loss by the judge’s hand only when both hold. Plain Ravina is entered as ravina-(i) by the project convention. The flags mark that he ruled the item impure and that he touched a creeping animal to it. Only the touch makes the loss his own act. -/
namespace Talmud.CollateralTakenByTheJudge
open Catalog

def paragraph3 : List String := ["רבינא", "אמר", "כגון", "שהיה", "לו", "בידו", "משכון", "ונטלו", "ממנו"]
def paragraph4 : List String := ["טימא", "את", "הטהור", "דאגעי", "ביה", "שרץ", "טיהר", "את", "הטמא", "שעירבן", "בין", "פירותיו:"]

def words : List String := paragraph3 ++ paragraph4
abbrev lossByHand (heldCollateral takenAway : Bool) : Bool := heldCollateral && takenAway
abbrev madeImpureByHand (ruledImpure touchedCreeper : Bool) : Bool := ruledImpure && touchedCreeper

def inPassage (p : Person) : Bool :=
  if p = «ravina-(i)» then decide ((words.drop 0).take 1 = ["רבינא"]) else
  false

theorem textualCase (c t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 2).take 7 = ["כגון", "שהיה", "לו", "בידו", "משכון", "ונטלו", "ממנו"]) ∧
    (lossByHand c t = true ↔ c = true ∧ t = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

theorem consequence (r t : Bool) :
    (inPassage «ravina-(i)» = true ∧
     (words.drop 9).take 6 = ["טימא", "את", "הטהור", "דאגעי", "ביה", "שרץ"]) ∧
    (madeImpureByHand r t = true → t = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> cases t <;> decide

end Talmud.CollateralTakenByTheJudge
