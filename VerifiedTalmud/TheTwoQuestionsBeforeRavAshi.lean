import VerifiedTalmud.Catalog
/-! 49a:12. Count the interrogative shared by the objections concerning the verse and the inference about consecrated property. Isolate the closing introduction. Its continuation belongs to the next paragraph. -/
namespace Talmud.TheTwoQuestionsBeforeRavAshi
open Catalog

def words : List String := ["א\"כ", "מאי", "לא", "בא", "הכתוב", "ועוד", "מאי", "ק\"ו", "להקדש", "ועוד", "הא", "אמר", "רב", "אשי"]

abbrev questions := words.filter (· == "מאי")
abbrev finalLead := words.drop 9

def inPassage (p : Person) : Bool :=
  if p = «rav-ashi» then decide ((words.drop 12).take 2 = ["רב", "אשי"]) else
  false

theorem textualCase  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 0).take 5 = ["א\"כ", "מאי", "לא", "בא", "הכתוב"] ∧
     (words.drop 5).take 4 = ["ועוד", "מאי", "ק\"ו", "להקדש"]) ∧
    (questions = ["מאי", "מאי"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav-ashi» = true ∧
     (words.drop 9).take 5 = ["ועוד", "הא", "אמר", "רב", "אשי"]) ∧
    (finalLead = ["ועוד","הא","אמר","רב","אשי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheTwoQuestionsBeforeRavAshi
