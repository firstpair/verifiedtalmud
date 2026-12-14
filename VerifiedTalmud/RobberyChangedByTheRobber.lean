import VerifiedTalmud.Catalog
/-! 6a:4–5. The first flag marks wood or wool transformed by the robber and the second the verse “that which he robbed.” Rava holds a forbidden act is otherwise ineffective; the verse makes robbery the exception. The first flag marks his own robbery and the second a robbery by his father. Only for his own does he add a fifth. -/
namespace Talmud.RobberyChangedByTheRobber
open Catalog

def paragraph4 : List String := ["אמר", "לך", "רבא", "שאני", "התם", "דאמר", "קרא", "(ויקרא", "ה,", "כג)", "אשר", "גזל", "כמה", "שגזל"]
def paragraph5 : List String := ["ולאביי", "האי", "אשר", "גזל", "מיבעי", "ליה", "על", "גזילו", "שלו", "מוסיף", "חומש", "על", "גזילו", "של", "אביו", "אינו", "מוסיף", "חומש"]

def words : List String := paragraph4 ++ paragraph5
abbrev keepsTransformed (transformed specialVerse : Bool) := transformed && specialVerse
abbrev addsFifth (ownRobbery fromFather : Bool) := ownRobbery && !fromFather

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 2).take 1 = ["רבא"]) else
  if p = «abaye» then decide ((words.drop 14).take 1 = ["ולאביי"]) else
  false

theorem textualCase (t v : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 10).take 4 = ["אשר", "גזל", "כמה", "שגזל"]) ∧
    (keepsTransformed t v = true ↔ t = true ∧ v = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases v <;> decide

theorem consequence (o f : Bool) :
    (inPassage «rava» = true ∧
     inPassage «abaye» = true ∧
     (words.drop 20).take 12 = ["על", "גזילו", "שלו", "מוסיף", "חומש", "על", "גזילו", "של", "אביו", "אינו", "מוסיף", "חומש"]) ∧
    (addsFifth o f = true ↔ o = true ∧ f = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases f <;> decide

end Talmud.RobberyChangedByTheRobber
