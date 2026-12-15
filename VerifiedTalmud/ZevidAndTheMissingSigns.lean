import VerifiedTalmud.Catalog
/-! 13a:1–2. Model the possibility of signs having disappeared as an obstacle to inference. This formalizes the argument in the passage only. Compare a standing concern with one limited to the exceptional circumstances under discussion. -/
namespace Talmud.ZevidAndTheMissingSigns
open Catalog

def paragraph1 : List String := ["ורב", "זביד", "אמר", "אין", "בנים", "בלא", "סימנים", "ונבדוק", "חיישינן", "שמא", "נשרו", "הניחא", "למ\"ד", "חוששין"]
def paragraph2 : List String := ["אלא", "למ\"ד", "אין", "חוששין", "מאי", "איכא", "למימר", "אפי'", "למ\"ד", "אין", "חוששין", "משום", "צער", "לידה", "חיישינן:"]

def words : List String := paragraph1 ++ paragraph2
abbrev speaker := «rav-zevid»
abbrev conclusive (usualConcern birth : Bool) := !(usualConcern || birth)

def inPassage (p : Person) : Bool :=
  if p = «rav-zevid» then decide ((words.drop 0).take 2 = ["ורב", "זביד"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 0).take 7 = ["ורב", "זביד", "אמר", "אין", "בנים", "בלא", "סימנים"] ∧
     (words.drop 7).take 4 = ["ונבדוק", "חיישינן", "שמא", "נשרו"]) ∧
    (speaker = «rav-zevid» ∧ conclusive c true = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c : Bool) :
    (inPassage «rav-zevid» = true ∧
     (words.drop 14).take 4 = ["אלא", "למ\"ד", "אין", "חוששין"] ∧
     (words.drop 25).take 4 = ["משום", "צער", "לידה", "חיישינן:"]) ∧
    (conclusive c false ≠ conclusive c true ↔ c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.ZevidAndTheMissingSigns
