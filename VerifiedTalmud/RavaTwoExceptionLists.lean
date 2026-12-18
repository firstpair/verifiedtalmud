import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 131b:10–11. Count each of the three pairings once. Let n be the number of cases under discussion. Each report names two exceptions to its general rule. The count n itself is not given in these lines. -/
namespace Talmud.RavaTwoExceptionLists
open Catalog

def paragraph10 : List String := ["איבעיא", "להו", "בת", "אצל", "הבנים", "ואשה", "אצל", "האחים", "ואשה", "אצל", "בני", "הבעל", "מהו"]
def paragraph11 : List String := ["אמר", "רבינא", "משמיה", "דרבא", "בכולהו", "לא", "קנה", "לבר", "מאשתו", "ארוסה", "ואשתו", "גרושה", "רב", "עוירא", "משמיה", "דרבא", "אמר", "בכולהו", "קני", "לבר", "מהאשה", "אצל", "האחין", "ואשה", "אצל", "בני", "הבעל"]

def words : List String := paragraph10 ++ paragraph11


def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 15).take 2 = ["משמיה", "דרבא"]) else
  if p = «rav-avira» then decide ((words.drop 26).take 1 = ["עוירא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «ravina-unspecified» then decide ((paragraph11.drop 1).take 1 = ["רבינא"]) else
  false

theorem textualCase (a b c : Nat) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-avira» = true ∧
     (words.drop 2).take 10 = ["בת", "אצל", "הבנים", "ואשה", "אצל", "האחים", "ואשה", "אצל", "בני", "הבעל"]) ∧
    (a = 1 → b = 1 → c = 1 → a + b + c = 3)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (e n a b : Nat) :
    (participant «ravina-unspecified» = true) ∧
    ((inPassage «rava» = true ∧
     inPassage «rav-avira» = true ∧
     (words.drop 17).take 8 = ["בכולהו", "לא", "קנה", "לבר", "מאשתו", "ארוסה", "ואשתו", "גרושה"] ∧
     (words.drop 30).take 10 = ["בכולהו", "קני", "לבר", "מהאשה", "אצל", "האחין", "ואשה", "אצל", "בני", "הבעל"]) ∧
    (e = 2 → e ≤ n → a = e → b = n - e → a + b = n)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RavaTwoExceptionLists
