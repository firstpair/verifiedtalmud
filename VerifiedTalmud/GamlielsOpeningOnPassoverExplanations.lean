import VerifiedTalmud.Catalog
/-! 116a:13. The objects of the verb appear on Pesachim 116b:1. Assume the continuation listing lamb, matza and bitter herbs. Test this requirement alone. -/
namespace Talmud.GamlielsOpeningOnPassoverExplanations
open Catalog

def words : List String := ["מתני׳", "רבן", "גמליאל", "היה", "אומר", "כל", "שלא", "אמר"]

abbrev speaker := «rabban-gamliel»
abbrev lastWords := words.drop 5
abbrev meets (lamb matza herbs : Bool) := lamb && matza && herbs

def inPassage (p : Person) : Bool :=
  if p = «rabban-gamliel» then decide ((words.drop 1).take 2 = ["רבן", "גמליאל"]) else
  false

theorem textualCase  :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 1).take 7 = ["רבן", "גמליאל", "היה", "אומר", "כל", "שלא", "אמר"]) ∧
    (speaker = «rabban-gamliel» ∧ lastWords = ["כל","שלא","אמר"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (l m h : Bool) :
    (inPassage «rabban-gamliel» = true ∧
     (words.drop 5).take 3 = ["כל", "שלא", "אמר"]) ∧
    (meets l m h = false ↔ l = false ∨ m = false ∨ h = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases m <;> cases h <;> decide

end Talmud.GamlielsOpeningOnPassoverExplanations
