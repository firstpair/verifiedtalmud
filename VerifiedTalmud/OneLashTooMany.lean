import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 32b:11–12. One lash beyond the assessed number, after which the court’s agent goes into exile. Rav Shimi of Neharde’a suggests he miscounted. Number the judges one to three: the first reads, the second counts, the third gives the order. The one who strikes does not count. -/
namespace Talmud.OneLashTooMany
open Catalog

def paragraph11 : List String := ["מתיב", "רבא", "הוסיף", "לו", "רצועה", "אחת", "ומת", "הרי", "זה", "גולה", "על", "ידו", "והא", "הכא", "דשוגג", "קרוב", "למזיד", "הוא", "דאיבעי", "אסוקי", "אדעתיה", "דמייתי", "אינשי", "בחדא", "רצועה", "וקתני", "הרי", "זה", "גולה", "אמר", "רב", "שימי", "מנהרדעא", "דטעי", "במנינא"]
def paragraph12 : List String := ["טפח", "ליה", "רבא", "בסנדליה", "אמר", "ליה", "אטו", "הוא", "מני", "והתניא", "גדול", "שבדיינין", "קורא", "והשני", "מונה", "והשלישי", "אומר", "הכהו"]

def words : List String := paragraph11 ++ paragraph12
abbrev counts (judge : Nat) : Bool := decide (judge = 2)

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 0).take 2 = ["מתיב", "רבא"]) else
  if p = «rav-shimi-of-nehardea» then decide ((words.drop 30).take 3 = ["רב", "שימי", "מנהרדעא"]) else
  false

theorem textualCase (a g : Nat) :
    (inPassage «rava» = true ∧
     inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 2).take 10 = ["הוסיף", "לו", "רצועה", "אחת", "ומת", "הרי", "זה", "גולה", "על", "ידו"]) ∧
    (g = a + 1 → g - a = 1 ∧ a < g) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rava» = true ∧
     inPassage «rav-shimi-of-nehardea» = true ∧
     (words.drop 45).take 8 = ["גדול", "שבדיינין", "קורא", "והשני", "מונה", "והשלישי", "אומר", "הכהו"]) ∧
    (counts 2 = true ∧ counts 1 = false ∧ counts 3 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.OneLashTooMany
