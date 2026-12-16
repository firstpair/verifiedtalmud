import VerifiedTalmud.Catalog
/-! 7:1:4. For an opening four handbreadths high and wide, measure the bottom in whole handbreadths. Require positive overlap. The relaxed reading adds three positions. Hold the specified perimeter of ninety-six fixed. Measure overlap in any discrete subdivision. A single unit meets the positive-overlap condition. No geometry is inferred from the unfinished round case. -/
namespace Talmud.AWindowPartlyWithinTen
open Catalog

def words : List String := ["לֹא", "סוֹף", "דָּבָר", "כָּל", "אַרְבָּעָה", "עַל", "אַרְבָּעָה", "בְּתוֹךְ", "עֲשָׂרָה.", "אֶלָּא", "אֲפִילוּ", "מִקָצַת", "אַרְבָּעָה", "בְּתוֹךְ", "עֲשָׂרָה", "כְמִי", "שֶׁכָּל", "אַרְבָּעָה", "עַל", "אַרְבָּעָה", "בְּתוֹךְ", "עֲשָׂרָה.", "הָיָה", "בָהּ", "הֵיקֵף", "תִּשְׁעִיֹם", "וְשִׁשָּׁה", "טְפָחִים.", "אֲפִילוּ", "כָּל", "שֶׁהוּא", "בְּתוֹךְ", "עֲשָׂרָה", "כְּמִי", "שֶׁכָּל", "אַרְבָּעָה", "עַל", "אַרְבָּעָה", "בְּתוֹךְ", "עֲשָׂרָה.", "הַיְתָה", "עֲגוּלָה", "וְהָיָה", "בוֹ", "הֵיקֵף", "תִּשְׁעִים", "וכו׳."]

abbrev overlaps1048 (bottom : Nat) := bottom < 10
abbrev entirely1048 (bottom : Nat) := bottom + 4 ≤ 10

theorem textualCase (b : Nat) :
    ((words.drop 0).take 9 = ["לֹא", "סוֹף", "דָּבָר", "כָּל", "אַרְבָּעָה", "עַל", "אַרְבָּעָה", "בְּתוֹךְ", "עֲשָׂרָה."] ∧
     (words.drop 9).take 6 = ["אֶלָּא", "אֲפִילוּ", "מִקָצַת", "אַרְבָּעָה", "בְּתוֹךְ", "עֲשָׂרָה"]) ∧
    (overlaps1048 b ∧ ¬ entirely1048 b ↔ b = 7 ∨ b = 8 ∨ b = 9) := by
  refine ⟨by decide, ?_⟩
  unfold overlaps1048 entirely1048
  omega

theorem consequence (u : Nat) :
    ((words.drop 22).take 6 = ["הָיָה", "בָהּ", "הֵיקֵף", "תִּשְׁעִיֹם", "וְשִׁשָּׁה", "טְפָחִים."] ∧
     (words.drop 28).take 5 = ["אֲפִילוּ", "כָּל", "שֶׁהוּא", "בְּתוֹךְ", "עֲשָׂרָה"]) ∧
    (0 < u → 1 ≤ u ∧ ¬ (0 < u ∧ u < 1)) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.AWindowPartlyWithinTen
