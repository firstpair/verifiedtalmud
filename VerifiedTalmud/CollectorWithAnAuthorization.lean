import VerifiedTalmud.Catalog
/-! 70a:7–8. The flags mark that he is a partner and that he seized the item. Ameimar would not take it from him; on the version that makes him a partner he keeps half. The flags mark that he is an agent and that he seized the item. Rav Ashi says the owner made him an agent, and so the halakha rules; an agent keeps nothing. -/
namespace Talmud.CollectorWithAnAuthorization
open Catalog

def paragraph7 : List String := ["אמר", "אמימר", "אי", "תפס", "לא", "מפקינן", "מיניה", "רב", "אשי", "אמר", "כיון", "דכתביה", "ליה", "כל", "דמתעני", "מן", "דינא", "קבילית", "עלי", "שליח", "שויה"]
def paragraph8 : List String := ["ואיכא", "דאמר", "שותפא", "שויה", "למאי", "נפקא", "מינה", "למיתפס", "פלגא", "והלכתא", "שליח", "שויה:"]

def words : List String := paragraph7 ++ paragraph8
abbrev keepsHalf (partner seized : Bool) : Bool := partner && seized
abbrev returnsAll (agent : Bool) (seized : Bool) : Bool := agent && seized

def inPassage (p : Person) : Bool :=
  if p = «amemar» then decide ((words.drop 0).take 3 = ["אמר", "אמימר", "אי"]) else
  if p = «rav-ashi» then decide ((words.drop 7).take 4 = ["רב", "אשי", "אמר", "כיון"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 2).take 5 = ["אי", "תפס", "לא", "מפקינן", "מיניה"]) ∧
    (keepsHalf true true = true ∧ keepsHalf false s = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (a : Bool) :
    (inPassage «amemar» = true ∧
     inPassage «rav-ashi» = true ∧
     (words.drop 30).take 2 = ["והלכתא", "שליח"]) ∧
    (returnsAll a true = a ∧ keepsHalf false true = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CollectorWithAnAuthorization
