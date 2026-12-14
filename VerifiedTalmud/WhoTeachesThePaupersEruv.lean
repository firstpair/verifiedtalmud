import VerifiedTalmud.Catalog
/-! 51b:5. Clause 1 is the statement about the pauper, clause 2 the statement that bread was allowed only as a leniency. ר"מ is Rabbi Meir. The clause is the statement of everyone, so the model assigns it to no single author (none). -/
namespace Talmud.WhoTeachesThePaupersEruv
open Catalog

def words : List String := ["וזו", "היא", "שאמרו", "מאן", "קתני", "לה", "ר\"מ", "ואהייא", "קאי", "אהא", "מי", "שבא", "בדרך", "וחשכה", "ולא", "אמרו", "מערבין", "בפת", "אלא", "להקל", "מאן", "קתני", "לה", "דברי", "הכל"]

abbrev clauseAuthor (clause : Nat) : Option Person := if clause = 1 then some «rabbi-meir» else none

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 5).take 3 = ["לה", "ר\"מ", "ואהייא"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 6 = ["וזו", "היא", "שאמרו", "מאן", "קתני", "לה"]) ∧
    (clauseAuthor 1 = some «rabbi-meir») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 16).take 9 = ["מערבין", "בפת", "אלא", "להקל", "מאן", "קתני", "לה", "דברי", "הכל"]) ∧
    (clauseAuthor 2 = none) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WhoTeachesThePaupersEruv
