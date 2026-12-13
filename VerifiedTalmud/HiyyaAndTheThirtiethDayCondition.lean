import VerifiedTalmud.Catalog
/-! 3:1:4. Model Rabbi Ḥiyya’s distinction by recording the time a competing bond ends. Moving that end forward one day tips the strict test only at the boundary between days twenty-nine and thirty. The use of a strict deadline is explicit. If an obstacle is later removed, comparing the original decision time with a later one gives opposed answers exactly for a removal in the intervening interval. A later change thus cannot be substituted for the earlier evaluation. -/
namespace Talmud.HiyyaAndTheThirtiethDayCondition
open Catalog

def words : List String := ["לְפִיכָךְ", "אִם", "מֵת", "הַשֵּׁינִי", "בְּתוֹךְ", "שְׁלֹשִׁים", "יוֹם", "אוֹ", "גֵירְשָׁהּ", "חָלוּ", "עֲלֶיהָ", "קִידּוּשֵׁי", "רִאשׁוֹן", "לְאַחַר", "שְׁלֹשִׁים", "יוֹם.", "מֵת", "לְאַחַר", "שְׁלֹשִׁים", "וְלֹא", "גֵירַשׁ", "לֹא", "חָלוּ", "עֲלֶיהָ", "קִידּוּשֵׁי", "הָרִאשׁוֹן.", "הָדָא", "דְתַנֵּי", "רִבִּי", "חִיָיה.", "כָּל", "תְּנַאי", "שֶׁנִּתְקַיֵים", "אַף", "עַל", "פִּי", "שֶׁבָּטַל", "לְאַחַר", "מִיכֵּן", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת.", "וְכָל", "תְּנַאי", "שֶׁבָּטַל", "בְּשְׁעַת", "קִידּוּשִׁין", "אַף", "עַל", "פִּי", "שֶׁמִּתְקַיֵים", "לְאַחַר", "מִיכֵּן", "אֵינָהּ", "מְקוּדֶּשֶׁת."]

def atTime (ended deadline : Nat) := ended < deadline

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 28).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase (d : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 1).take 8 = ["אִם", "מֵת", "הַשֵּׁינִי", "בְּתוֹךְ", "שְׁלֹשִׁים", "יוֹם", "אוֹ", "גֵירְשָׁהּ"] ∧
     (words.drop 13).take 3 = ["לְאַחַר", "שְׁלֹשִׁים", "יוֹם."] ∧
     (words.drop 16).take 5 = ["מֵת", "לְאַחַר", "שְׁלֹשִׁים", "וְלֹא", "גֵירַשׁ"]) ∧
    ((atTime d 30 ∧ ¬ atTime (d+1) 30) ↔ d = 29) := by
  refine ⟨by decide, ?_⟩
  unfold atTime
  omega

theorem consequence (d t u : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     (words.drop 30).take 9 = ["כָּל", "תְּנַאי", "שֶׁנִּתְקַיֵים", "אַף", "עַל", "פִּי", "שֶׁבָּטַל", "לְאַחַר", "מִיכֵּן"] ∧
     (words.drop 47).take 8 = ["אַף", "עַל", "פִּי", "שֶׁמִּתְקַיֵים", "לְאַחַר", "מִיכֵּן", "אֵינָהּ", "מְקוּדֶּשֶׁת."]) ∧
    ((¬ atTime d t ∧ atTime d u) ↔ t ≤ d ∧ d < u) := by
  refine ⟨by decide, ?_⟩
  unfold atTime
  omega

end Talmud.HiyyaAndTheThirtiethDayCondition
