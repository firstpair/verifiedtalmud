import VerifiedTalmud.Catalog
/-! 1:2:1. The flag says the House of Hillel is followed. The House of Shammai fix the first of Shevaṭ, the House of Hillel the fifteenth. The mishna lists years, remissions, Jubilees, planting and vegetables, five purposes; the number counts listed purposes. -/
namespace Talmud.NewYearForTrees
open Catalog

def words : List String := ["משנה:", "בְּאֶחָד", "בְּתִשְׁרֵי", "רֹאשׁ", "הַשָּׁנָה", "לַשָּׁנִים", "וְלַשְּׁמִיטִּין", "וְלַיּוֹבֵילוֹת", "וְלַנְּטִיעָה", "וְלַיְרָקוֹת.", "בְּאֶחָד", "בִּשְׁבָט", "רֹאשׁ", "הַשָּׁנָה", "לָאִילָן", "כְּדִבְרֵי", "בֵית", "שַׁמַּאי.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "בַּחֲמִשָּׁה", "עָשָׂר", "בּוֹ:"]

abbrev treeNewYear (followsHillel : Bool) : Nat := if followsHillel then 15 else 1
abbrev tishreiPurposes : Nat := 5

theorem textualCase (h : Bool) :
    ((words.drop 10).take 8 = ["בְּאֶחָד", "בִּשְׁבָט", "רֹאשׁ", "הַשָּׁנָה", "לָאִילָן", "כְּדִבְרֵי", "בֵית", "שַׁמַּאי."]) ∧
    ((treeNewYear h = 15 ↔ h = true) ∧ treeNewYear h - 1 ≤ 14) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (k : Nat) :
    ((words.drop 1).take 9 = ["בְּאֶחָד", "בְּתִשְׁרֵי", "רֹאשׁ", "הַשָּׁנָה", "לַשָּׁנִים", "וְלַשְּׁמִיטִּין", "וְלַיּוֹבֵילוֹת", "וְלַנְּטִיעָה", "וְלַיְרָקוֹת."]) ∧
    (k < tishreiPurposes ↔ k ≤ 4) := by
  refine ⟨by decide, ?_⟩
  unfold tishreiPurposes
  omega

end Talmud.NewYearForTrees
