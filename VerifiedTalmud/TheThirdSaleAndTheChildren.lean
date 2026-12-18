import VerifiedTalmud.Catalog
/-! 46b:14–15. Fix the repeated-sale case. The bar on redeeming the father coexists with permission to redeem the children after his death. Assume redemption between sales. Count prior sales so the current one raises the count by one. -/
namespace Talmud.TheThirdSaleAndTheChildren
open Catalog

def paragraph14 : List String := ["מתני׳", "המוכר", "את", "עצמו", "ואת", "בניו", "לעובדי", "כוכבים", "אין", "פודין", "אותו", "אבל", "פודין", "את", "הבנים", "לאחר", "מיתת", "אביהן:"]
def paragraph15 : List String := ["גמ׳", "אמר", "רב", "אסי", "והוא", "שמכר", "ושנה", "ושילש"]

def words : List String := paragraph14 ++ paragraph15
abbrev penalty1321 (sales : Nat) := 3 ≤ sales
abbrev children1321 (fatherDead : Bool) := fatherDead = true

def inPassage (p : Person) : Bool :=
  if p = «rav-assi» then decide ((words.drop 20).take 2 = ["רב", "אסי"]) else
  false

theorem textualCase  :
    (inPassage «rav-assi» = true ∧
     (words.drop 8).take 10 = ["אין", "פודין", "אותו", "אבל", "פודין", "את", "הבנים", "לאחר", "מיתת", "אביהן:"]) ∧
    (penalty1321 3 ∧ children1321 true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (n : Nat) :
    (inPassage «rav-assi» = true ∧
     (words.drop 22).take 4 = ["והוא", "שמכר", "ושנה", "ושילש"]) ∧
    ((¬ penalty1321 n ∧ penalty1321 (n + 1)) ↔ n = 2) := by
  refine ⟨by decide, ?_⟩
  unfold penalty1321
  omega

end Talmud.TheThirdSaleAndTheChildren
