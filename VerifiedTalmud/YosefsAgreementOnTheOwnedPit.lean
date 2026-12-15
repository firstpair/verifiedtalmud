import VerifiedTalmud.Catalog
/-! 50a:4. In the private-property example, ownership of the pit is retained. The two coordinates record liability according to both disputants. Outside the owned case this argument supplies no joint verdict. None represents a limit of the quoted argument. -/
namespace Talmud.YosefsAgreementOnTheOwnedPit
open Catalog

def words : List String := ["ורב", "יוסף", "אמר", "בבור", "ברה\"י", "כולי", "עלמא", "לא", "פליגי", "דמחייב", "מאי", "טעמא", "בעל", "הבור", "אמר", "רחמנא", "בבור", "דאית", "ליה", "בעלים", "עסקינן"]

abbrev reported (privateCase owned : Bool) := if privateCase && owned then some (true,true) else none

def inPassage (p : Person) : Bool :=
  if p = «rav-yosef-b-chiyya» then decide ((words.drop 0).take 2 = ["ורב", "יוסף"]) else
  false

theorem textualCase  :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 3).take 7 = ["בבור", "ברה\"י", "כולי", "עלמא", "לא", "פליגי", "דמחייב"]) ∧
    (reported true true = some (true,true)) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    (inPassage «rav-yosef-b-chiyya» = true ∧
     (words.drop 12).take 9 = ["בעל", "הבור", "אמר", "רחמנא", "בבור", "דאית", "ליה", "בעלים", "עסקינן"]) ∧
    (reported p false = none ∧ (reported p true ≠ none ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.YosefsAgreementOnTheOwnedPit
