import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3b:14. The subject and object of the refusal in Genesis 39:10 are Joseph and Potiphar’s wife. The exposition divides the end of the citation into two clauses. Elazar associates the first phrase with this world and the second with the world to come. The interpretation concerns what would have followed from consenting. -/
namespace Talmud.ElazarOnTheTwoClausesOfJosephsRefusal
open Catalog

def words : List String := ["ר\"א", "אומר", "קשורה", "בו", "ככלב", "שנאמר", "(בראשית", "לט,", "י)", "ולא", "שמע", "אליה", "לשכב", "אצלה", "להיות", "עמה", "לשכב", "אצלה", "בעולם", "הזה", "להיות", "עמה", "לעולם", "הבא"]

abbrev byHer124 := (words.drop 12).take 2
abbrev withHer124 := (words.drop 14).take 2

def inPassage (p : Person) : Bool :=
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 0).take 1 = ["ר\"א"]) else
  if p = «joseph» then decide ((words.drop 10).take 1 = ["שמע"]) else
  if p = «wife-of-potiphar» then decide ((words.drop 11).take 1 = ["אליה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «joseph» = true ∧
     inPassage «wife-of-potiphar» = true ∧
     (words.drop 0).take 5 = ["ר\"א", "אומר", "קשורה", "בו", "ככלב"] ∧
     (words.drop 9).take 7 = ["ולא", "שמע", "אליה", "לשכב", "אצלה", "להיות", "עמה"]) ∧
    (byHer124 = ["לשכב","אצלה"] ∧ withHer124 = ["להיות","עמה"]) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «joseph» = true ∧
     inPassage «wife-of-potiphar» = true ∧
     (words.drop 16).take 8 = ["לשכב", "אצלה", "בעולם", "הזה", "להיות", "עמה", "לעולם", "הבא"]) ∧
    ((words.drop 16).take 2 = byHer124 ∧ (words.drop 20).take 2 = withHer124 ∧ words[19]? = some "הזה" ∧ words[23]? = some "הבא") := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.ElazarOnTheTwoClausesOfJosephsRefusal
