import VerifiedTalmud.Catalog
/-! 16a:12. Record the practices Mordecai resumed separately from the conditions describing Haman. Retain the order of the descriptions when matching each to the explanation in the passage. -/
namespace Talmud.TwoReturnsAfterTheRoyalProcession
open Catalog

def words : List String := ["והיינו", "דכתיב", "וישב", "מרדכי", "אל", "שער", "המלך", "אמר", "רב", "ששת", "ששב", "לשקו", "ולתעניתו", "והמן", "נדחף", "אל", "ביתו", "אבל", "וחפוי", "ראש", "אבל", "על", "בתו", "וחפוי", "ראש", "על", "שאירע", "לו"]

abbrev returnsTo := [(«mordekhai», ["sackcloth","fasting"]), («haman», ["mourning","covered head"])]
abbrev causes := [("mourning","daughter"), ("covered head","own experience")]

def inPassage (p : Person) : Bool :=
  if p = «mordekhai» then decide ((words.drop 3).take 1 = ["מרדכי"]) else
  if p = «rav-sheshet» then decide ((words.drop 8).take 2 = ["רב", "ששת"]) else
  if p = «haman» then decide ((words.drop 13).take 1 = ["והמן"]) else
  false

theorem textualCase  :
    (inPassage «mordekhai» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «haman» = true ∧
     (words.drop 2).take 5 = ["וישב", "מרדכי", "אל", "שער", "המלך"] ∧
     (words.drop 7).take 6 = ["אמר", "רב", "ששת", "ששב", "לשקו", "ולתעניתו"]) ∧
    (returnsTo.lookup «mordekhai» = some ["sackcloth","fasting"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «mordekhai» = true ∧
     inPassage «rav-sheshet» = true ∧
     inPassage «haman» = true ∧
     (words.drop 13).take 7 = ["והמן", "נדחף", "אל", "ביתו", "אבל", "וחפוי", "ראש"] ∧
     (words.drop 20).take 8 = ["אבל", "על", "בתו", "וחפוי", "ראש", "על", "שאירע", "לו"]) ∧
    (returnsTo.lookup «haman» = some (causes.map Prod.fst) ∧ causes.map Prod.snd = ["daughter","own experience"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReturnsAfterTheRoyalProcession
