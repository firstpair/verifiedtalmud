import VerifiedTalmud.Catalog
/-! 33a:11–12. Fix witnesses who could establish the fine. Even a merely causal monetary interest counts on this view. The defendant has not admitted liability. Leave open whether the possibility of an exempting admission itself makes the claim indirect. -/
namespace Talmud.PossibleAdmissionAndTestimonyToAFine
open Catalog

def paragraph11 : List String := ["ורבנן", "דהתם", "כמאן", "סבירא", "להו", "אילימא", "כר'", "אלעזר", "בר\"ש", "דהכא", "הא", "קאמר", "דבר", "הגורם", "לממון", "כממון", "דמי"]
def paragraph12 : List String := ["אלא", "כרבנן", "דהכא", "דאמרי", "דבר", "הגורם", "לממון", "לאו", "כממון", "דמי", "מאי", "כיון", "דאילו", "מודה", "מיפטר", "לאו", "ממונא", "קא", "כפר", "ליה", "או", "דלמא", "השתא", "מיהא", "לא", "אודי"]

def words : List String := paragraph11 ++ paragraph12
abbrev monetary (indirectCounts possibleAdmissionDecisive : Bool) := indirectCounts || !possibleAdmissionDecisive

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-shimon» then decide ((words.drop 6).take 3 = ["כר'", "אלעזר", "בר\"ש"]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 10).take 7 = ["הא", "קאמר", "דבר", "הגורם", "לממון", "כממון", "דמי"]) ∧
    (monetary true p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (p : Bool) :
    (inPassage «rabbi-elazar-b-shimon» = true ∧
     (words.drop 21).take 6 = ["דבר", "הגורם", "לממון", "לאו", "כממון", "דמי"] ∧
     (words.drop 28).take 15 = ["כיון", "דאילו", "מודה", "מיפטר", "לאו", "ממונא", "קא", "כפר", "ליה", "או", "דלמא", "השתא", "מיהא", "לא", "אודי"]) ∧
    (monetary false p = true ↔ p = false) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.PossibleAdmissionAndTestimonyToAFine
