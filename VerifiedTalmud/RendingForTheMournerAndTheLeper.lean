import VerifiedTalmud.Catalog
/-! 15a:22–24. The first flag marks a mourner, the second a leper. The Torah forbade the sons of Aaron to rend their garments in their mourning, which implies that every other mourner is obligated to rend. The flags are as before. The verse “his garments shall be rent” obligates the leper as well; the case of one who is ostracized remains unresolved (15a:23) and is not modeled. -/
namespace Talmud.RendingForTheMournerAndTheLeper
open Catalog

def paragraph22 : List String := ["אבל", "חייב", "בקריעה", "דקאמר", "להו", "רחמנא", "לבני", "אהרן", "(ויקרא", "י,", "ו)", "לא", "תפרומו", "מכלל", "דכ\"ע", "מיחייבי"]
def paragraph23 : List String := ["מנודה", "מהו", "בקריעה", "תיקו"]
def paragraph24 : List String := ["מצורע", "מהו", "בקריעה", "ת\"ש", "(ויקרא", "יג,", "מה)", "בגדיו", "יהיו", "פרומים", "שיהו", "מקורעין", "שמע", "מינה"]

def words : List String := paragraph22 ++ paragraph23 ++ paragraph24
abbrev mustRend (mourner leper : Bool) : Bool := mourner || leper

def inPassage (p : Person) : Bool :=
  if p = «aaron» then decide ((words.drop 7).take 1 = ["אהרן"]) else
  false

theorem textualCase (l : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 0).take 3 = ["אבל", "חייב", "בקריעה"]) ∧
    (mustRend true l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem consequence (m : Bool) :
    (inPassage «aaron» = true ∧
     (words.drop 27).take 5 = ["בגדיו", "יהיו", "פרומים", "שיהו", "מקורעין"]) ∧
    (mustRend m true = true ∧ mustRend false false = false) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

end Talmud.RendingForTheMournerAndTheLeper
