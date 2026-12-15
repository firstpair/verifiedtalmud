import VerifiedTalmud.Catalog
/-! 64b:15–16. Model a conflict in which recovering both is impossible. The competing owner can be the father or any other person. The final form prefixes the source marker to the first word of the citation, resolving the challenge concerning בך. -/
namespace Talmud.PriorityAndTheLimitingWord
open Catalog

def paragraph15 : List String := ["ורבנן", "לא", "דרשי", "בך", "והתנן", "אבידתו", "ואבידת", "אביו", "שלו", "קודמת", "ואמרינן", "מאי", "טעמא", "ואמר", "רב", "יהודה", "אמר", "קרא", "(דברים", "טו,", "ד)", "אפס", "כי", "לא", "יהיה", "בך", "אביון", "שלו", "קודמת", "לשל", "כל", "אדם"]
def paragraph16 : List String := ["והתם", "מאפס"]

def words : List String := paragraph15 ++ paragraph16
abbrev selfFirst (own competing : Bool) := own && competing
abbrev answer := paragraph16

def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 14).take 2 = ["רב", "יהודה"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 5).take 5 = ["אבידתו", "ואבידת", "אביו", "שלו", "קודמת"] ∧
     (words.drop 13).take 5 = ["ואמר", "רב", "יהודה", "אמר", "קרא"] ∧
     (words.drop 27).take 5 = ["שלו", "קודמת", "לשל", "כל", "אדם"]) ∧
    (selfFirst true c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence  :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     (words.drop 21).take 6 = ["אפס", "כי", "לא", "יהיה", "בך", "אביון"] ∧
     (words.drop 32).take 2 = ["והתם", "מאפס"]) ∧
    (answer = ["והתם","מאפס"] ∧ paragraph15[21]? = some "אפס") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.PriorityAndTheLimitingWord
