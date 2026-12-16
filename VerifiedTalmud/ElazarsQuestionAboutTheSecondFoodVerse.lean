import VerifiedTalmud.Catalog
/-! 36a:15. The first citation speaks of placing water on seed. The argument asks why another formulation is needed once this case is given. The second quotation speaks more generally of food. The closing question asks about the need for these words and leaves the answer to the continuation. -/
namespace Talmud.ElazarsQuestionAboutTheSecondFoodVerse
open Catalog

def words : List String := ["רבי", "אלעזר", "נמי", "מיתורי", "קראי", "קאמר", "מכדי", "כתיב", "(ויקרא", "יא,", "לח)", "וכי", "יותן", "מים", "על", "זרע", "מכל", "האוכל", "אשר", "יאכל", "למה", "לי"]

abbrev clauses122 := (words[15]!,words[17]!)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 2 = ["רבי", "אלעזר"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 0).take 6 = ["רבי", "אלעזר", "נמי", "מיתורי", "קראי", "קאמר"] ∧
     (words.drop 11).take 5 = ["וכי", "יותן", "מים", "על", "זרע"]) ∧
    (words[13]? = some "מים" ∧ clauses122.1 = "זרע") := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 16).take 6 = ["מכל", "האוכל", "אשר", "יאכל", "למה", "לי"]) ∧
    (clauses122.2 = "האוכל" ∧ words.drop 20 = ["למה","לי"]) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarsQuestionAboutTheSecondFoodVerse
