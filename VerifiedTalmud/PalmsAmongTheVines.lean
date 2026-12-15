import VerifiedTalmud.Catalog
/-! 92a:3. Compare one unit of each crop at a common valuation with no transaction costs. Assume the reported exchange asymmetry. Compare retaining a vine with retaining a palm. -/
namespace Talmud.PalmsAmongTheVines
open Catalog

def words : List String := ["רב", "חסדא", "חזא", "תאלי", "בי", "גופני", "אמר", "ליה", "לאריסיה", "עקרינהו", "גופני", "קני", "דקלי", "דקלי", "לא", "קני", "גופני:"]

abbrev buys (asset price : Nat) := price ≤ asset

def inPassage (p : Person) : Bool :=
  if p = «rav-chisda» then decide ((words.drop 0).take 2 = ["רב", "חסדא"]) else
  false

theorem textualCase (v p : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 10).take 7 = ["גופני", "קני", "דקלי", "דקלי", "לא", "קני", "גופני:"]) ∧
    ((buys v p ∧ ¬ buys p v) ↔ p < v) := by
  refine ⟨by decide, ?_⟩
  unfold buys; omega

theorem consequence (v p : Nat) :
    (inPassage «rav-chisda» = true ∧
     (words.drop 9).take 4 = ["עקרינהו", "גופני", "קני", "דקלי"]) ∧
    (buys v p → ¬ buys p v → (buys v v ∧ buys v p) ∧ ¬ (buys p p ∧ buys p v)) := by
  refine ⟨by decide, ?_⟩
  unfold buys; omega

end Talmud.PalmsAmongTheVines
