import VerifiedTalmud.Catalog
/-! 1:1:10. Order stages by natural numbers. This is the food condition on liability, keeping other conditions separate. Identify the first food stage for figs with the onset of ripening, without waiting for full ripeness. -/
namespace Talmud.TheOnsetOfRipeningForFigs
open Catalog

def words : List String := ["וְכָל", "שֶׁאֵין", "תְּחִילָּתוֹ", "אוֹכֶל", "אֲבָל", "סוֹפוֹ", "אוֹכֶל", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיֵּעָשֶׂה", "אוֹכֶל.", "מַה", "אִית", "לָךְ", "כְּהָדָא.", "דְּתַנִּינָן", "דְּבַתְרָה", "מֵאֵימָתַי", "פֵּירוֹת", "חַיָיבִין", "בְּמַעְשְׂרוֹת", "תְּאֵינִים", "מִשֶּׁיַּבְחִילוּ."]

abbrev stage1105 (firstFood now : Nat) := firstFood ≤ now

theorem textualCase (f n : Nat) :
    ((words.drop 0).take 12 = ["וְכָל", "שֶׁאֵין", "תְּחִילָּתוֹ", "אוֹכֶל", "אֲבָל", "סוֹפוֹ", "אוֹכֶל", "אֵינוֹ", "חַיָיב", "עַד", "שֶׁיֵּעָשֶׂה", "אוֹכֶל."]) ∧
    (¬ stage1105 f n ↔ n < f) := by
  refine ⟨by decide, ?_⟩
  unfold stage1105
  omega

theorem consequence (ripen n : Nat) :
    ((words.drop 18).take 6 = ["מֵאֵימָתַי", "פֵּירוֹת", "חַיָיבִין", "בְּמַעְשְׂרוֹת", "תְּאֵינִים", "מִשֶּׁיַּבְחִילוּ."]) ∧
    (¬ stage1105 ripen n ∧ stage1105 ripen (n+1) ↔ ripen = n+1) := by
  refine ⟨by decide, ?_⟩
  unfold stage1105
  omega

end Talmud.TheOnsetOfRipeningForFigs
