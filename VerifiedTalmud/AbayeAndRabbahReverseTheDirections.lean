import VerifiedTalmud.Catalog
/-! 61b:16. Use two values for the two axes. Switching twice restores the initial axis, whereas switching once never leaves it unchanged. The appeal follows the two contrasting orientations and the restoration. It belongs to the explanation at the end of the episode. -/
namespace Talmud.AbayeAndRabbahReverseTheDirections
open Catalog

def words : List String := ["רבה", "הוו", "שדיין", "ליה", "לבני", "מזרח", "ומערב", "אזל", "אביי", "שדנהו", "צפון", "ודרום", "על", "רבה", "תרצנהו", "אמר", "מאן", "האי", "דקמצער", "לי", "אנא", "כר'", "עקיבא", "סבירא", "לי", "דאמר", "בכל", "מקום", "אסור:"]

def turn (eastWest : Bool) := !eastWest

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 0).take 1 = ["רבה"]) else
  if p = «abaye» then decide ((words.drop 8).take 1 = ["אביי"]) else
  if p = «rabbi-akiva» then decide ((words.drop 22).take 1 = ["עקיבא"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 5).take 2 = ["מזרח", "ומערב"] ∧
     (words.drop 10).take 2 = ["צפון", "ודרום"] ∧
     (words.drop 12).take 3 = ["על", "רבה", "תרצנהו"]) ∧
    (turn (turn a) = a ∧ turn a ≠ a) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «abaye» = true ∧
     inPassage «rabbi-akiva» = true ∧
     (words.drop 7).take 2 = ["אזל", "אביי"] ∧
     (words.drop 20).take 5 = ["אנא", "כר'", "עקיבא", "סבירא", "לי"] ∧
     (words.drop 26).take 3 = ["בכל", "מקום", "אסור:"]) ∧
    (5 < 7 ∧ 10 < 14 ∧ 14 < 22) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbayeAndRabbahReverseTheDirections
