import VerifiedTalmud.Catalog
/-! 70b:5–6. The first flag says the comparison is taken broadly, the second that the creature is a bird, the third that it is livestock. Birds are of the kind whose necks are pinched, so they are pure whatever the breadth of the comparison. A goat is neither a bird nor a heifer; it is pure only if the comparison extends to the kind “livestock”. The dilemma is left open. -/
namespace Talmud.GoatWithItsNeckBroken
open Catalog

def paragraph5 : List String := ["בעי", "רבי", "ירמיה", "ערף", "עז", "מהו"]
def paragraph6 : List String := ["אווזין", "ותרנגולין", "טעמא", "מאי", "דמינא", "דעופות", "נינהו", "אבל", "עז", "לאו", "מינא", "דעגלה", "נינהו", "או", "דילמא", "מינא", "דבהמה", "הוא"]

def words : List String := paragraph5 ++ paragraph6
abbrev pureCarcass (broadKind bird livestock : Bool) : Bool := bird || (broadKind && livestock)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 1).take 2 = ["רבי", "ירמיה"]) else
  false

theorem textualCase (k l : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 10).take 3 = ["דמינא", "דעופות", "נינהו"]) ∧
    (pureCarcass k true l = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases l <;> decide

theorem consequence (k : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 19).take 5 = ["או", "דילמא", "מינא", "דבהמה", "הוא"]) ∧
    (pureCarcass k false true = k) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

end Talmud.GoatWithItsNeckBroken
