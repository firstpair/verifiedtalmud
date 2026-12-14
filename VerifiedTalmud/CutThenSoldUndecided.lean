import VerifiedTalmud.Catalog
/-! 78b:25–26. Rav Pappa’s dilemma is left unresolved (teiku): none marks an undecided ruling. The thief pays fourfold or fivefold even when he gave it to another who slaughtered or sold it for him. The first flag marks the theft, the second an agent. -/
namespace Talmud.CutThenSoldUndecided
open Catalog

def paragraph25 : List String := ["בעי", "רב", "פפא", "גנבה", "קטעה", "ומכרה", "מהו", "מי", "אמרינן", "מאי", "דגנב", "הא", "לא", "זבין", "או", "דלמא", "מה", "דזבין", "הא", "לא", "שייר", "תיקו:"]
def paragraph26 : List String := ["תנו", "רבנן", "גנב", "ונתן", "לאחר", "וטבח", "גנב", "ונתן", "לאחר", "ומכר"]

def words : List String := paragraph25 ++ paragraph26
abbrev ruling (cutBeforeSale : Bool) : Option Bool := if cutBeforeSale then none else some true
abbrev liable45 (stole byAgent : Bool) : Bool := stole

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 0).take 3 = ["בעי", "רב", "פפא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     (words.drop 3).take 4 = ["גנבה", "קטעה", "ומכרה", "מהו"]) ∧
    (ruling true = none ∧ ruling false = some true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    (inPassage «rav-pappa» = true ∧
     (words.drop 24).take 4 = ["גנב", "ונתן", "לאחר", "וטבח"]) ∧
    (liable45 true a = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CutThenSoldUndecided
