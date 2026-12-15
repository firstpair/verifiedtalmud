import VerifiedTalmud.Catalog
/-! 17a:4. The short original gives the chain. The aligned edition supplies the same-animal qualification for combining subthreshold amounts. Use common units and the aligned explanation of this fragment. Compare only the proposed combination of blood and flesh. -/
namespace Talmud.HaninReportsZeiraOnCombiningTheMeasure
open Catalog

def words : List String := ["גמ׳", "אמר", "רב", "חנין", "אמר", "רב", "זעירא", "וכן"]

abbrev chain := [«rebbi-hanin»,«rav-zera»]
abbrev reaches (same : Bool) (blood flesh threshold : Nat) := same = true ∧ threshold ≤ blood + flesh

def inPassage (p : Person) : Bool :=
  if p = «rebbi-hanin» then decide ((words.drop 2).take 2 = ["רב", "חנין"]) else
  if p = «rav-zera» then decide ((words.drop 5).take 2 = ["רב", "זעירא"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 1).take 6 = ["אמר", "רב", "חנין", "אמר", "רב", "זעירא"]) ∧
    (chain.reverse = [«rav-zera»,«rebbi-hanin»] ∧ «rebbi-hanin» ≠ «rav-zera») := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (s : Bool) (b f t : Nat) :
    (inPassage «rebbi-hanin» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 1).take 7 = ["אמר", "רב", "חנין", "אמר", "רב", "זעירא", "וכן"]) ∧
    (b < t → f < t → (reaches s b f t ↔ s = true ∧ t-b ≤ f)) := by
  refine ⟨by decide, ?_⟩
  cases s <;> simp [reaches] <;> omega

end Talmud.HaninReportsZeiraOnCombiningTheMeasure
