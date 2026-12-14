import VerifiedTalmud.Catalog
/-! 7:1:8. The first flag marks that the owner began harvesting the tree, the second that the tree is marked out (a dripping olive), the third Rebbi Yose’s view. For an ordinary tree, having started on it counts. The flags are as above. Since the tree is marked, in Rebbi Yose’s view even if he began on it, it is as if he had not. Following the convention since round 71, this Amoraic Rebbi Yose is taken to be Rebbi Yose bar Zevida. -/
namespace Talmud.MarkedDrippingOliveTree
open Catalog

def words : List String := ["רִבִי", "יוֹנָה", "בְּעִי", "הָהֵן", "זַיִת", "נְטִיפָה", "הוֹאִיל", "וְהוּא", "מְסוּיָים", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹסֵי", "אֲפִילוּ", "הִתְחִיל", "בּוֹ", "כְּמִי", "שֶׁלֹּא", "הִתְחִיל", "בּוֹ."]

abbrev startCounts (started marked yoseView : Bool) := started && !(marked && yoseView)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yonah» then decide ((words.drop 0).take 3 = ["רִבִי", "יוֹנָה", "בְּעִי"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 11).take 3 = ["דְּרִבִּי", "יוֹסֵי", "אֲפִילוּ"]) else
  false

theorem textualCase (y m : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 3).take 6 = ["הָהֵן", "זַיִת", "נְטִיפָה", "הוֹאִיל", "וְהוּא", "מְסוּיָים"]) ∧
    (startCounts true false y = true ∧ startCounts false m y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> cases m <;> decide

theorem consequence (x : Bool) :
    (inPassage «rabbi-yonah» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 13).take 7 = ["אֲפִילוּ", "הִתְחִיל", "בּוֹ", "כְּמִי", "שֶׁלֹּא", "הִתְחִיל", "בּוֹ."]) ∧
    (startCounts true true true = false ∧ startCounts true true false = true) := by
  refine ⟨by decide, ?_⟩
  cases x <;> decide

end Talmud.MarkedDrippingOliveTree
