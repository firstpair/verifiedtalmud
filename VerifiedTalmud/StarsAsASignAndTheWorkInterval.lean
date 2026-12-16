import VerifiedTalmud.Catalog
/-! 1:1:5. Treat visibility of stars as the excluded upper endpoint of the interval. The passage expressly calls the citation a hint. Model the following watch as beginning at the boundary. The division supplies an illustration without proving the legal definition of night. -/
namespace Talmud.StarsAsASignAndTheWorkInterval
open Catalog

def words : List String := ["סִימָן", "לְדָבָר", "מִשֶּׁיֵּצְאוּ", "הַכּוֹכָבִים.", "וְאַף", "עַל", "פִּי", "שֶׁאֵין", "רְאַיָּה", "לְדָבָר", "זֵכֶר", "לְדָבָר", "וַאֲנַחְנוּ", "עוֹשִׂים", "בַּמְּלָאכָה", "וְחֶצְיָים", "מַחֲזִיקִים", "בָּרְמָחִים", "מֵעֲלוֹת", "הַשַּׁחַר", "עַד", "צֵאת", "הַכּוֹכָבִים.", "וּכְתִיב", "וְהָיָה", "לָנוּ", "הַלַּיְלָה", "לְמִשְׁמָר", "וְהַיּוֹם", "לִמְלָאכָה."]

abbrev work104 (dawn stars t : Nat) := dawn ≤ t ∧ t < stars

theorem textualCase (d s t : Nat) :
    ((words.drop 0).take 4 = ["סִימָן", "לְדָבָר", "מִשֶּׁיֵּצְאוּ", "הַכּוֹכָבִים."] ∧
     (words.drop 18).take 5 = ["מֵעֲלוֹת", "הַשַּׁחַר", "עַד", "צֵאת", "הַכּוֹכָבִים."]) ∧
    (d ≤ t → (¬ work104 d s t ↔ s ≤ t)) := by
  refine ⟨by decide, ?_⟩
  unfold work104
  omega

theorem consequence (d s t u : Nat) :
    ((words.drop 24).take 6 = ["וְהָיָה", "לָנוּ", "הַלַּיְלָה", "לְמִשְׁמָר", "וְהַיּוֹם", "לִמְלָאכָה."]) ∧
    (work104 d s t → s ≤ u → t < u) := by
  refine ⟨by decide, ?_⟩
  unfold work104
  omega

end Talmud.StarsAsASignAndTheWorkInterval
