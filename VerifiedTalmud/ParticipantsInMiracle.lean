import VerifiedTalmud.Catalog
/-! 3a:1. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.ParticipantsInMiracle
open Catalog

def words : List String := ["מאי", "לאתויי", "נשים", "וכדר'", "יהושע", "בן", "לוי", "דאמר", "ר'", "יהושע", "בן", "לוי", "נשים", "חייבות", "במקרא", "מגילה", "שאף", "הן", "היו", "באותו", "הנס"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-yehoshua-b-levi» then atWords ["יהושע", "בן", "לוי"] else
  []

theorem premise :
    witness «rabbi-yehoshua-b-levi» = [4, 9] ∧
    atWords ["לאתויי", "נשים"] = [1] ∧
    atWords ["יהושע", "בן", "לוי"] = [4, 9] := by decide

theorem analysis :
    witness «rabbi-yehoshua-b-levi» = [4, 9] ∧
    atWords ["נשים", "חייבות", "במקרא", "מגילה"] = [12] ∧
    atWords ["שאף", "הן", "היו", "באותו", "הנס"] = [16] := by decide

end Talmud.ParticipantsInMiracle
