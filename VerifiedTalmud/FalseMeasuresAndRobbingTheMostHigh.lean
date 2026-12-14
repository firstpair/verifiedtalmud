import VerifiedTalmud.Catalog
/-! 88b:8–9. The flags mark false measures and a cheat who still knows whom he cheated; usually he does not. In the verse on robbing a person, “sin” comes before “trespass”; with consecrated property the order is reversed. -/
namespace Talmud.FalseMeasuresAndRobbingTheMostHigh
open Catalog

def paragraph8 : List String := ["ואלא", "מאי", "עודפייהו", "דהתם", "אפשר", "בתשובה", "והכא", "לא", "אפשר", "בתשובה"]
def paragraph9 : List String := ["וא\"ר", "לוי", "קשה", "גזל", "הדיוט", "יותר", "מגזל", "גבוה", "שזה", "הקדים", "חטא", "למעילה", "וזה", "הקדים", "מעילה", "לחטא"]

def words : List String := paragraph8 ++ paragraph9
abbrev canRepent (falseMeasures knowsVictims : Bool) : Bool := !falseMeasures || knowsVictims
abbrev sinBeforeTrespass (ordinaryVictim isRobbery : Bool) : Bool := isRobbery && ordinaryVictim

def inPassage (p : Person) : Bool :=
  if p = «rabbi-levi» then decide ((words.drop 11).take 1 = ["לוי"]) else
  false

theorem textualCase (k : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 3).take 7 = ["דהתם", "אפשר", "בתשובה", "והכא", "לא", "אפשר", "בתשובה"]) ∧
    (canRepent true k = true ↔ k = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (o : Bool) :
    (inPassage «rabbi-levi» = true ∧
     (words.drop 12).take 6 = ["קשה", "גזל", "הדיוט", "יותר", "מגזל", "גבוה"]) ∧
    (sinBeforeTrespass o true = true ↔ o = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.FalseMeasuresAndRobbingTheMostHigh
