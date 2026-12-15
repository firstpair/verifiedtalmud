import VerifiedTalmud.Catalog
/-! 4a:1. Like an ox that gored three kinds of animal, three acts make one an imbecile. Rav Pappa says the baraita’s single sign, one who loses all he is given, would have made Rav Huna retract. -/
namespace Talmud.IfRavHunaHadHeardTheBaraita
open Catalog

def words : List String := ["כמי", "שנגח", "שור", "חמור", "וגמל", "ונעשה", "מועד", "לכל", "אמר", "רב", "פפא", "אי", "שמיע", "ליה", "לרב", "הונא", "הא", "דתניא", "אי", "זהו", "שוטה", "זה", "המאבד", "כל", "מה", "שנותנים", "לו", "הוה", "הדר", "ביה"]

abbrev imbecile (acts : Nat) (losesAll : Bool) : Bool := decide (3 ≤ acts) || losesAll
abbrev speaker : Person := «rav-pappa»

def inPassage (p : Person) : Bool :=
  if p = «rav-pappa» then decide ((words.drop 9).take 2 = ["רב", "פפא"]) else
  if p = «rav-huna» then decide ((words.drop 14).take 2 = ["לרב", "הונא"]) else
  false

theorem textualCase  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 5).take 3 = ["ונעשה", "מועד", "לכל"]) ∧
    (imbecile 3 false = true ∧ imbecile 2 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-pappa» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 22).take 7 = ["המאבד", "כל", "מה", "שנותנים", "לו", "הוה", "הדר"]) ∧
    (speaker = «rav-pappa» ∧ imbecile 1 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IfRavHunaHadHeardTheBaraita
