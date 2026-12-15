import VerifiedTalmud.Catalog
/-! 41b:1. Assume for this objection that a ruling covering every case would settle the fast question if included. Read Rabba’s unanswered inquiry as evidence of nonresolution, as in the objection. No answer to the underlying fast question is inferred. -/
namespace Talmud.ScopeOfTheUnansweredFastQuestion
open Catalog

def words : List String := ["דאי", "סלקא", "דעתך", "אכולהו", "הא", "בעי", "מיניה", "רבה", "מרב", "יהודה", "ולא", "פשט", "ליה"]

abbrev consistentScope (allCases coversFast resolved : Bool) := !(allCases && coversFast) || resolved

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 7).take 1 = ["רבה"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 8).take 2 = ["מרב", "יהודה"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 0).take 4 = ["דאי", "סלקא", "דעתך", "אכולהו"]) ∧
    (consistentScope true true r = true ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (a c : Bool) :
    (inPassage «rabbah-b-nachmani» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 4).take 9 = ["הא", "בעי", "מיניה", "רבה", "מרב", "יהודה", "ולא", "פשט", "ליה"]) ∧
    (consistentScope a c false = true ↔ a = false ∨ c = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases c <;> decide

end Talmud.ScopeOfTheUnansweredFastQuestion
