import VerifiedTalmud.Catalog
/-! 92a:12. The flag says whether the person has knowledge. His Maker will not have mercy. -/
namespace Talmud.NoMercyWithoutKnowledge
open Catalog

def words : List String := ["ואמר", "ר'", "אלעזר", "כל", "אדם", "שאין", "בו", "דעה", "אסור", "לרחם", "עליו", "שנאמר", "(ישעיהו", "כז,", "יא)", "כי", "לא", "עם", "בינות", "הוא", "על", "כן", "לא", "ירחמנו", "עושהו", "ויוצרו", "לא", "יחוננו"]

abbrev mercy3505 (knowledge : Bool) : Bool := knowledge

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 3 = ["ואמר", "ר'", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 3).take 8 = ["כל", "אדם", "שאין", "בו", "דעה", "אסור", "לרחם", "עליו"]) ∧
    (mercy3505 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 20).take 5 = ["על", "כן", "לא", "ירחמנו", "עושהו"]) ∧
    (mercy3505 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.NoMercyWithoutKnowledge
