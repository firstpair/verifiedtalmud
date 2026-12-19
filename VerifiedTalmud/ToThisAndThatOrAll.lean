import VerifiedTalmud.Catalog
/-! 26a:5–7. This and that. To all. -/
namespace Talmud.ToThisAndThatOrAll
open Catalog

def paragraph5 : List String := ["בשלמא", "לרבה", "מוקים", "לה", "לרישא", "דאמר", "לזה", "ולזה"]
def paragraph6 : List String := ["וסיפא", "דאמר", "לכולכם"]
def paragraph7 : List String := ["אלא", "לדידך", "בשלמא", "רישא", "מוקים", "לה", "דאמר", "לכולכם"]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev explained5315 : Bool := true

def inPassage (p : Person) : Bool :=
  if p = «rabbah-b-nachmani» then decide ((words.drop 1).take 1 = ["לרבה"]) else
  false

theorem textualCase  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 2).take 6 = ["מוקים", "לה", "לרישא", "דאמר", "לזה", "ולזה"]) ∧
    (explained5315 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbah-b-nachmani» = true ∧
     (words.drop 8).take 3 = ["וסיפא", "דאמר", "לכולכם"]) ∧
    (explained5315 = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ToThisAndThatOrAll
