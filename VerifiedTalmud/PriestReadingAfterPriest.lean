import VerifiedTalmud.Catalog
/-! 59b:21–22. First flag: the onlooker sits until the end; second: he leaves early. Those sitting see he is counted, so the concern is only for those leaving. First flag: the question came from the Galileans; second: it was sent to Rabbi Ḥelbo. Both hold of this report. -/
namespace Talmud.PriestReadingAfterPriest
open Catalog

def paragraph21 : List String := ["ולמאן", "אי", "ליושבין", "הא", "קא", "חזו", "ליה", "אלא", "ליוצאין"]
def paragraph22 : List String := ["שלחו", "ליה", "בני", "גלילא", "לרבי", "חלבו", "אחריהן"]

def words : List String := paragraph21 ++ paragraph22
abbrev concern (sitting : Bool) (leaving : Bool) : Bool := !sitting && leaving
abbrev askedOf (galileans : Bool) (helbo : Bool) : Bool := galileans && helbo

def inPassage (p : Person) : Bool :=
  if p = «rabbi-helbo» then decide ((words.drop 13).take 2 = ["לרבי", "חלבו"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 7).take 2 = ["אלא", "ליוצאין"]) ∧
    (concern true l = false ∧ concern false true = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-helbo» = true ∧
     (words.drop 9).take 7 = ["שלחו", "ליה", "בני", "גלילא", "לרבי", "חלבו", "אחריהן"]) ∧
    (askedOf true true = true ∧ askedOf g false = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PriestReadingAfterPriest
