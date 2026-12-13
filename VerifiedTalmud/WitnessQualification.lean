import VerifiedTalmud.Catalog
/-! 117b:7. Exact locations of the names and the relevant clauses in this paragraph. Indices count words from zero. -/
namespace Talmud.WitnessQualification
open Catalog

def words : List String := ["עד", "אומר", "מת:", "פשיטא", "דאין", "דבריו", "של", "אחד", "במקום", "שנים", "לא", "צריכא", "בפסולי", "עדות", "וכדר'", "נחמיה"]

def atWords (phrase : List String) :=
  (List.range words.length).filter fun i => phrase.isPrefixOf (words.drop i)
def witness (p : Person) : List Nat :=
  if p = «rabbi-nehemiyah» then atWords ["נחמיה"] else
  []

theorem initial :
    witness «rabbi-nehemiyah» = [15] ∧
    atWords ["פשיטא"] = [3] ∧
    atWords ["דאין", "דבריו", "של", "אחד", "במקום", "שנים"] = [4] := by decide

theorem qualification :
    witness «rabbi-nehemiyah» = [15] ∧
    atWords ["לא", "צריכא"] = [10] ∧
    atWords ["בפסולי", "עדות", "וכדר'", "נחמיה"] = [12] := by decide

end Talmud.WitnessQualification
