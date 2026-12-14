import VerifiedTalmud.Catalog
/-! 79b:14–15. The men are half pure and half impure, p each, and w women, all pure, add to the pure. On the second Pesaḥ women are optional and are left out, so the men are half and half; Rav holds that half does not perform it. The numbers stand for any equal and unequal halves. -/
namespace Talmud.WomenTipTheBalance
open Catalog

def paragraph14 : List String := ["רב", "מתריץ", "לה", "כגון", "שהיו", "ישראל", "מחצה", "טמאין", "ומחצה", "טהורין", "ונשים", "עודפות", "על", "הטהורים", "וקסבר", "נשים", "בראשון", "חובה", "ובשני", "רשות"]
def paragraph15 : List String := ["בראשון", "לא", "עבדי", "דהוי", "ליה", "מיעוט", "ומיעוטא", "לא", "עבדי", "בראשון", "ובשני", "לא", "עבדי", "דל", "נשים", "מינייהו", "והוו", "להו", "פלגא", "ופלגא", "ופלגא", "לא", "עבדי", "בשני"]

def words : List String := paragraph14 ++ paragraph15
def doesSecondPesach (impure pure : Nat) (halfCounts : Bool) : Bool := decide (impure < pure) || (decide (impure = pure) && halfCounts)

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 0).take 2 = ["רב", "מתריץ"]) else
  false

theorem textualCase (p w : Nat) :
    (inPassage «rav» = true ∧
     (words.drop 10).take 4 = ["ונשים", "עודפות", "על", "הטהורים"]) ∧
    (0 < w → p < p + w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rav» = true ∧
     (words.drop 40).take 4 = ["ופלגא", "לא", "עבדי", "בשני"]) ∧
    (doesSecondPesach 50 50 false = false ∧ doesSecondPesach 40 60 false = true ∧ doesSecondPesach 50 50 true = true) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WomenTipTheBalance
