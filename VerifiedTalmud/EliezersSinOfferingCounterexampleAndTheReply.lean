import VerifiedTalmud.Catalog
/-! 10a:21–22. Use the aligned account of a sin offering slaughtered under the wrong designation. It is disqualified despite lacking a fixed time. The second paragraph introduces the new speaker without giving the response. -/
namespace Talmud.EliezersSinOfferingCounterexampleAndTheReply
open Catalog

def paragraph21 : List String := ["אמר", "לו", "רבי", "אליעזר", "חטאת", "תוכיח"]
def paragraph22 : List String := ["אמר", "לו", "רבי", "יהושע"]

def words : List String := paragraph21 ++ paragraph22
abbrev speakers := [«rabbi-eliezer-b-hyrcanus»,«rabbi-yehoshua-b-hananyah»]
abbrev counterexample (fixed disqualified : Bool) := disqualified && !fixed
abbrev reply := paragraph22.drop 4

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 2).take 2 = ["רבי", "אליעזר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 8).take 2 = ["רבי", "יהושע"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 0).take 6 = ["אמר", "לו", "רבי", "אליעזר", "חטאת", "תוכיח"]) ∧
    (speakers.head? = some «rabbi-eliezer-b-hyrcanus» ∧ (counterexample f true = true ↔ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence  :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 6).take 4 = ["אמר", "לו", "רבי", "יהושע"]) ∧
    (speakers.Nodup ∧ speakers.getLast? = some «rabbi-yehoshua-b-hananyah» ∧ reply = []) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.EliezersSinOfferingCounterexampleAndTheReply
