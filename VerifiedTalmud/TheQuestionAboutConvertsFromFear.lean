import VerifiedTalmud.Catalog
/-! 38b:10. Model fear as one sufficient explanation of the damages classification in the question. Represent all other explanations by a single alternative. Check the opening interrogative and the last two words. The passage here gives the question alone. -/
namespace Talmud.TheQuestionAboutConvertsFromFear
open Catalog

def words : List String := ["למימרא", "דסבר", "ר\"מ", "כותים", "גרי", "אריות", "הן"]

abbrev observed (fear alternative : Bool) := fear || alternative

def inPassage (p : Person) : Bool :=
  if p = «rabbi-meir» then decide ((words.drop 2).take 1 = ["ר\"מ"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 7 = ["למימרא", "דסבר", "ר\"מ", "כותים", "גרי", "אריות", "הן"]) ∧
    ((∀ f : Bool, observed f a = true → f = true) ↔ a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence  :
    (inPassage «rabbi-meir» = true ∧
     (words.drop 0).take 3 = ["למימרא", "דסבר", "ר\"מ"]) ∧
    (words.head? = some "למימרא" ∧ words.reverse.take 2 = ["הן","אריות"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.TheQuestionAboutConvertsFromFear
