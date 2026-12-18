import VerifiedTalmud.Catalog
/-! 8:11:1. Use collectible values in a single unit with no competing claims. Compare the set-aside funds alone with the same funds plus other property, capped by the amount due. Follow the aligned reading of the lien. Compare the post-divorce gap with a restored marriage without deriving an amount. -/
namespace Talmud.AllPropertyAndTheRenewedKetubah
open Catalog

def words : List String := ["משנה:", "לֹא", "יֹאמַר", "לָהּ", "הֲרֵי", "כְתוּבָּתֵיךְ", "מוּנַחַת", "עַל", "הַשּׁוּלְחָן", "אֶלָּא", "כָל", "נְכָסַיי", "אַחֲרָאִין", "לִכְתוּבָּתֵיךְ.", "גֵּירְשָׁהּ", "אֵין", "לָהּ", "כְּתוּבָּהּ.", "הֶחֱזִירָהּ", "הֲרֵי", "הִיא", "כְּכָל", "הַנָּשִׁים", "וְיֵשׁ", "לָהּ", "כְּתוּבָּהּ."]

abbrev secured1787 (claim funds other : Nat) := min claim (funds + other)
abbrev lien1787 (divorced restored : Bool) := !divorced || restored

theorem textualCase (c f a : Nat) :
    ((words.drop 1).take 13 = ["לֹא", "יֹאמַר", "לָהּ", "הֲרֵי", "כְתוּבָּתֵיךְ", "מוּנַחַת", "עַל", "הַשּׁוּלְחָן", "אֶלָּא", "כָל", "נְכָסַיי", "אַחֲרָאִין", "לִכְתוּבָּתֵיךְ."]) ∧
    (secured1787 c f 0 < secured1787 c f a ↔ f < c ∧ 0 < a) := by
  refine ⟨by decide, ?_⟩
  unfold secured1787
  omega

theorem consequence (d : Bool) :
    ((words.drop 14).take 12 = ["גֵּירְשָׁהּ", "אֵין", "לָהּ", "כְּתוּבָּהּ.", "הֶחֱזִירָהּ", "הֲרֵי", "הִיא", "כְּכָל", "הַנָּשִׁים", "וְיֵשׁ", "לָהּ", "כְּתוּבָּהּ."]) ∧
    (lien1787 d false ≠ lien1787 d true ↔ d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

end Talmud.AllPropertyAndTheRenewedKetubah
