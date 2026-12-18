import VerifiedTalmud.Catalog
/-! 36b:1–2. Rava introduces the implied household arrangement at 36a:17. Restrict the comparison to children of the bailee and outsiders, with all other conditions fixed. Compare the Nehardean inference with a hypothetical rule imposing liability solely for transfers to minors. -/
namespace Talmud.TheBaileeAndAnAdultChild
open Catalog

def paragraph1 : List String := ["על", "דעת", "אשתו", "ובניו", "הוא", "מפקיד"]
def paragraph2 : List String := ["אמרי", "נהרדעי", "דיקא", "נמי", "דקתני", "או", "שמסרן", "לבנו", "ובתו", "הקטנים", "חייב", "הא", "לבנו", "ולבתו", "הגדולים", "פטור", "מכלל", "דלאחרים", "לא", "שנא", "גדולים", "ולא", "שנא", "קטנים", "חייב", "דאם", "כן", "ליתני", "קטנים", "סתמא", "שמע", "מינה"]

def words : List String := paragraph1 ++ paragraph2
def context36ap17 : List String := ["אמר", "רבא", "כל", "המפקיד"]
abbrev liable1990 (child adult : Bool) := !(child && adult)
def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((context36ap17.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (c : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 0).take 6 = ["על", "דעת", "אשתו", "ובניו", "הוא", "מפקיד"] ∧
     (words.drop 11).take 11 = ["או", "שמסרן", "לבנו", "ובתו", "הקטנים", "חייב", "הא", "לבנו", "ולבתו", "הגדולים", "פטור"]) ∧
    (liable1990 c false ≠ liable1990 c true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c a : Bool) :
    (inPassage «rava» = true ∧
     (words.drop 22).take 14 = ["מכלל", "דלאחרים", "לא", "שנא", "גדולים", "ולא", "שנא", "קטנים", "חייב", "דאם", "כן", "ליתני", "קטנים", "סתמא"]) ∧
    (liable1990 c a ≠ (!a) ↔ c = false ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

end Talmud.TheBaileeAndAnAdultChild
