import VerifiedTalmud.Catalog
/-! 15a:10. Record the two explanations of the queen’s distress as reported readings of the verb. Verify the original word and its repetition in the question independently of the difference in interpretation. -/
namespace Talmud.TwoReadingsOfTheQueensDistress
open Catalog

def words : List String := ["ותתחלחל", "המלכה", "מאי", "ותתחלחל", "אמר", "רב", "שפירסה", "נדה", "ור'", "ירמיה", "אמר", "שהוצרכה", "לנקביה"]

inductive Reading where | menstrual | bowel deriving DecidableEq
abbrev gloss (p : Person) : Option Reading := if p = «rav» then some .menstrual else if p = «rabbi-yirmeyah» then some .bowel else none

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 4).take 2 = ["אמר", "רב"]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 8).take 2 = ["ור'", "ירמיה"]) else
  false

theorem textualCase  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 4).take 4 = ["אמר", "רב", "שפירסה", "נדה"] ∧
     (words.drop 8).take 5 = ["ור'", "ירמיה", "אמר", "שהוצרכה", "לנקביה"]) ∧
    (gloss «rav» = some .menstrual ∧ gloss «rabbi-yirmeyah» = some .bowel) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     (words.drop 0).take 4 = ["ותתחלחל", "המלכה", "מאי", "ותתחלחל"]) ∧
    (words[0]! = words[3]! ∧ gloss «rav» ≠ gloss «rabbi-yirmeyah») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TwoReadingsOfTheQueensDistress
