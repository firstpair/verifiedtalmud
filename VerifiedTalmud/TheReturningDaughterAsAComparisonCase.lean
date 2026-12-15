import VerifiedTalmud.Catalog
/-! 74b:1–2. True denotes teruma. Take the eligible returning daughter in the aligned explanation as counted among Aaron’s descendants for this argument. The response excludes the disqualified daughter from the relevant legal class. This is a classification for the verse only. -/
namespace Talmud.TheReturningDaughterAsAComparisonCase
open Catalog

def paragraph1 : List String := ["בזרעו", "של", "אהרן", "הוי", "אומר", "זו", "תרומה", "ואימא", "בחזה", "ושוק", "אינה", "בחוזרת"]
def paragraph2 : List String := ["תרומה", "נמי", "אינה", "בחללה", "חללה", "לאו", "זרעו", "דאהרן", "היא"]

def words : List String := paragraph1 ++ paragraph2
abbrev counterexample (counted allowed : Bool) := counted && !allowed

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 2).take 1 = ["אהרן"]) else
  false

theorem textualCase (t : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 3).take 9 = ["הוי", "אומר", "זו", "תרומה", "ואימא", "בחזה", "ושוק", "אינה", "בחוזרת"]) ∧
    (counterexample true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem consequence (a : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 12).take 9 = ["תרומה", "נמי", "אינה", "בחללה", "חללה", "לאו", "זרעו", "דאהרן", "היא"]) ∧
    (counterexample false a = false ∧ counterexample true false = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.TheReturningDaughterAsAComparisonCase
