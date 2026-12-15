import VerifiedTalmud.Catalog
/-! 138b:3–4. The first flag says the brim extends a handbreadth, the second that the hat fits tightly. The first answer: forbidden with a handbreadth brim, permitted without. Rav Sheshet son of Rav Idi permits the hat. A cloak extended a handbreadth makes no tent, so the brim cannot be the reason. The difference is whether the hat is tight on the head; a loose one is forbidden lest it blow off and be carried, as the commentators explain. -/
namespace Talmud.FeltHatWithAHandbreadthBrim
open Catalog

def paragraph3 : List String := ["ואמר", "רב", "ששת", "בריה", "דרב", "אידי", "האי", "סיאנא", "שרי", "והאיתמר", "סיאנא", "אסור", "לא", "קשיא", "הא", "דאית", "ביה", "טפח", "הא", "דלית", "ביה", "טפח"]
def paragraph4 : List String := ["אלא", "מעתה", "שרביב", "בגלימא", "טפח", "ה\"נ", "דמיחייב", "אלא", "לא", "קשיא", "הא", "דמיהדק", "הא", "דלא", "מיהדק"]

def words : List String := paragraph3 ++ paragraph4
abbrev forbiddenFirstAnswer (brimHandbreadth tight : Bool) : Bool := brimHandbreadth
abbrev forbiddenFinalAnswer (brimHandbreadth tight : Bool) : Bool := !tight

def inPassage (p : Person) : Bool :=
  if p = «rav-sheshet-b-rav-idi» then decide ((words.drop 1).take 5 = ["רב", "ששת", "בריה", "דרב", "אידי"]) else
  false

theorem textualCase  :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     (words.drop 14).take 8 = ["הא", "דאית", "ביה", "טפח", "הא", "דלית", "ביה", "טפח"]) ∧
    (forbiddenFirstAnswer true false = true ∧ forbiddenFirstAnswer false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a b : Bool) :
    (inPassage «rav-sheshet-b-rav-idi» = true ∧
     (words.drop 32).take 5 = ["הא", "דמיהדק", "הא", "דלא", "מיהדק"]) ∧
    (forbiddenFinalAnswer a b = true ↔ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.FeltHatWithAHandbreadthBrim
