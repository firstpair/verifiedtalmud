import VerifiedTalmud.Catalog
/-! 64a:12–13. The first flag says the wife reports what the third party told her, the second that she has a migo. Her report through the third party cannot be believed where the third party himself is not. If she says the husband gave the bill to the third party for divorce in her presence, she is believed, since she could have claimed that the husband handed it to her directly. -/
namespace Talmud.ThirdPartyAndTheWifesWord
open Catalog

def paragraph12 : List String := ["אמר", "רבה", "ומודה", "רב", "הונא", "דאי", "אמרה", "איהי", "לדידי", "אמר", "לי", "שליש", "דלגירושין", "יהביה", "ניהליה", "מהימנא", "מי", "איכא", "מידי", "דשליש", "גופיה", "לא", "מהימן", "ואיהי", "מהימנא"]
def paragraph13 : List String := ["אלא", "אי", "אמרה", "קמאי", "דידי", "לגרושין", "יהביה", "ניהליה", "מהימנא", "מיגו", "דאי", "בעיא", "אמרה", "לדידה", "יהביה", "ניהליה", "בעל"]

def words : List String := paragraph12 ++ paragraph13
abbrev wifeBelieved (viaThirdParty hasMigo : Bool) : Bool := hasMigo && !viaThirdParty

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 3 = ["אמר", "רבה", "ומודה"]) else
  if p = «rav-huna» then decide ((words.drop 3).take 3 = ["רב", "הונא", "דאי"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 16).take 9 = ["מי", "איכא", "מידי", "דשליש", "גופיה", "לא", "מהימן", "ואיהי", "מהימנא"]) ∧
    (wifeBelieved true m = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 34).take 8 = ["מיגו", "דאי", "בעיא", "אמרה", "לדידה", "יהביה", "ניהליה", "בעל"]) ∧
    (wifeBelieved false true = true ∧ wifeBelieved false false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ThirdPartyAndTheWifesWord
