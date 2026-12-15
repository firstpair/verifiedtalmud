import VerifiedTalmud.Catalog
/-! 93b:8–9. Up to the value of the animals he guards: when the cost exceeds their worth, he pays only their worth. Rav Pappa asks Abaye; the first flag marks the owner’s familiarity with his own animals, the second the extra trouble of finding others. Abaye says each of these is a gain even when the money is repaid. -/
namespace Talmud.GuardsAndSticksUpToTheirValue
open Catalog

def paragraph8 : List String := ["ועד", "כמה", "עד", "כדי", "דמיהן", "והיכן", "מצינו", "בשומר", "שכר", "שחייב", "באונסין", "דהדר", "שקיל", "דמיהן", "מבעל", "הבית"]
def paragraph9 : List String := ["א\"ל", "רב", "פפא", "לאביי", "אי", "הכי", "מאי", "אהני", "ליה", "מינה", "נפקא", "מינה", "לכושרא", "דחיותא", "אי", "נמי", "לטרחא", "יתירתא"]

def words : List String := paragraph8 ++ paragraph9
abbrev maxPay (value cost : Nat) : Nat := min value cost
abbrev ownerGains (familiarity extraTrouble : Bool) : Bool := familiarity || extraTrouble

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 17).take 3 = ["רב", "פפא", "לאביי"]) else
  if p = «abaye» then decide ((words.drop 17).take 3 = ["רב", "פפא", "לאביי"]) else
  false

theorem textualCase (v c : Nat) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 0).take 5 = ["ועד", "כמה", "עד", "כדי", "דמיהן"]) ∧
    (v ≤ c → maxPay v c = v) := by
  refine ⟨by decide, ?_⟩
  unfold maxPay
  omega

theorem consequence (t : Bool) :
    (inPassage «rav-pappa» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 26).take 8 = ["נפקא", "מינה", "לכושרא", "דחיותא", "אי", "נמי", "לטרחא", "יתירתא"]) ∧
    (ownerGains true t = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.GuardsAndSticksUpToTheirValue
