import VerifiedTalmud.Catalog
/-! 28b:4–5. The first flag marks a half brother and the second the half brother of a half brother. The son of his mother’s husband is already his brother, so the clause seems redundant. The clause is needed for the brother of the brother: the stepfather’s son by another woman, who shares no parent with him, is still disqualified. -/
namespace Talmud.BrotherOfTheHalfBrother
open Catalog

def paragraph4 : List String := ["ובעל", "אמו", "הוא", "ובנו", "וחתנו:", "בנו", "היינו", "אחיו"]
def paragraph5 : List String := ["אמר", "רבי", "ירמיה", "לא", "נצרכא", "אלא", "לאחי", "האח"]

def words : List String := paragraph4 ++ paragraph5
abbrev relatedWitness (halfBrother brotherOfHalfBrother : Bool) := halfBrother || brotherOfHalfBrother

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yirmeyah» then decide ((words.drop 8).take 3 = ["אמר", "רבי", "ירמיה"]) else
  false

theorem textualCase (b : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 5).take 3 = ["בנו", "היינו", "אחיו"]) ∧
    (relatedWitness true b = true) := by
  refine ⟨by decide, ?_⟩
  cases b <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 11).take 5 = ["לא", "נצרכא", "אלא", "לאחי", "האח"]) ∧
    (relatedWitness h true = true ∧ relatedWitness false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.BrotherOfTheHalfBrother
