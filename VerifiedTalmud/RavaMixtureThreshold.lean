import VerifiedTalmud.Catalog
/-! 31a:4–5. Model only the amount carrying first-degree impurity in Rava’s example. The whole equals one required measure in common units. Each part alone must fall short, while the second part must cover the first part’s deficit. -/
namespace Talmud.RavaMixtureThreshold
open Catalog

def paragraph4 : List String := ["אמר", "רבא", "מנא", "אמינא", "לה", "דתנן", "כביצה", "אוכל", "ראשון", "וכביצה", "אוכל", "שני", "שבללן", "זה", "בזה", "ראשון", "חלקן", "זה", "שני", "וזה", "שני", "הא", "חזר", "ועירבן", "ראשון", "הוי"]
def paragraph5 : List String := ["ממאי", "מדקתני", "סיפא", "נפל", "זה", "בעצמו", "וזה", "בעצמו", "על", "ככר", "של", "תרומה", "פסלוה", "נפלו", "שניהן", "כאחת", "עשאוה", "שניה"]

def words : List String := paragraph4 ++ paragraph5
def restored (amount left right : Nat) := left < amount ∧ right < amount ∧ amount ≤ left + right

def inPassage (p : Person) : Bool :=
  if p = «rava» then decide ((words.drop 1).take 1 = ["רבא"]) else
  false

theorem textualCase (m x : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 16).take 5 = ["חלקן", "זה", "שני", "וזה", "שני"] ∧
     (words.drop 21).take 5 = ["הא", "חזר", "ועירבן", "ראשון", "הוי"]) ∧
    (restored m x (m-x) ↔ 0 < x ∧ x < m) := by
  refine ⟨by decide, ?_⟩
  unfold restored
  omega

theorem consequence (m x y : Nat) :
    (inPassage «rava» = true ∧
     (words.drop 29).take 5 = ["נפל", "זה", "בעצמו", "וזה", "בעצמו"] ∧
     (words.drop 39).take 5 = ["נפלו", "שניהן", "כאחת", "עשאוה", "שניה"]) ∧
    (restored m x y ↔ x < m ∧ m-x ≤ y ∧ y < m) := by
  refine ⟨by decide, ?_⟩
  unfold restored
  omega

end Talmud.RavaMixtureThreshold
