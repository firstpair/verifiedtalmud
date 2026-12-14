import VerifiedTalmud.Catalog
/-! 7b:6–7. The numbers count portions and recipients. They exchanged their meals with each other: sending portions requires two portions to at least one person. Neither of the two has a catalog entry, so they are not named. The flags mark drinking and still telling “cursed is Haman” from “blessed is Mordecai”. One must drink until he cannot tell them apart. -/
namespace Talmud.PortionsExchangedAndPurimDrinking
open Catalog

def paragraph6 : List String := ["אביי", "בר", "אבין", "ור'", "חנינא", "בר", "אבין", "מחלפי", "סעודתייהו", "להדדי"]
def paragraph7 : List String := ["אמר", "רבא", "מיחייב", "איניש", "לבסומי", "בפוריא", "עד", "דלא", "ידע", "בין", "ארור", "המן", "לברוך", "מרדכי"]

def words : List String := paragraph6 ++ paragraph7
abbrev fulfills (portions recipients : Nat) : Bool := decide (2 ≤ portions) && decide (1 ≤ recipients)
abbrev drunkEnough (drank distinguishes : Bool) : Bool := drank && !distinguishes

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 10).take 2 = ["אמר", "רבא"]) else
  if p = «haman» then decide ((words.drop 21).take 1 = ["המן"]) else
  if p = «mordekhai» then decide ((words.drop 23).take 1 = ["מרדכי"]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rava» = true ∧
     inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 7).take 3 = ["מחלפי", "סעודתייהו", "להדדי"]) ∧
    (fulfills 2 1 = true ∧ fulfills p 0 = false) := by
  refine ⟨by decide, ?_⟩
  simp [fulfills]

theorem consequence (d : Bool) :
    (inPassage «rava» = true ∧
     inPassage «haman» = true ∧
     inPassage «mordekhai» = true ∧
     (words.drop 16).take 8 = ["עד", "דלא", "ידע", "בין", "ארור", "המן", "לברוך", "מרדכי"]) ∧
    (drunkEnough d true = false ∧ drunkEnough true false = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.PortionsExchangedAndPurimDrinking
