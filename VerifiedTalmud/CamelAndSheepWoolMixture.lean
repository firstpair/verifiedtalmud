import VerifiedTalmud.Catalog
/-! 9:1:1. Camel wool and sheep wool carded together follow the majority; the arguments are the amounts of camel and of sheep wool. An even mixture is treated as sheep wool, so it is forbidden with linen. -/
namespace Talmud.CamelAndSheepWoolMixture
open Catalog

def words : List String := ["משנה:", "אֵינוֹ", "אָסוּר", "מִשּׁוּם", "כִּלְאַיִם", "אֶלָּא", "צֶמֶר", "וּפִשְׁתִּים.", "וְאֵינוֹ", "מִטָּמֵא", "בִּנְגָעִים", "אֶלָּא", "צֶמֶר", "וּפִשְׁתִּים.", "אֵין", "הַכֹּהֲנִים", "לוֹבְשִׁין", "לְשַׁמֵּשׁ", "בַּמִּקְדָּשׁ", "אֶלָּא", "צֶמֶר", "וּפִשְׁתִּים.", "צֶמֶר", "גְּמָלִים", "וְצֶמֶר", "רְחֵלִים", "שֶׁטְּרָפָן", "זֶה", "בְזֶה", "אִם", "רוֹב", "מִן", "הַגְּמָלִים", "מוּתָּר.", "אִם", "רוֹב", "מִן", "הָרְחֵלִים", "אָסוּר.", "מֶחֱצָה", "לְמֶחֱצָה", "אָסוּר.", "וְכֵן", "הַקַּנַּבִּס", "וְהַפִּשְׁתָּן", "שֶׁטְּרָפָן", "זֶה", "בְזֶה.", "הַשֵּׂירָיִין", "וְהַכַּלָּךְ", "אֵין", "בָּהֶן", "מִשּׁוּם", "כִּלְאַיִם", "אֲבָל", "אֲסוּרִין", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.", "הַכָּרִים", "וְהַכְּסָתוֹת", "אֵין", "בָּהֶן", "מִשּׁוּם", "כִּלְאַיִם", "וּבִלְבַד", "שֶׁלֹּא", "יְהֵא", "בְשָׂרוֹ", "נוֹגְעַ", "בָּהֶן.", "אֵין", "עֲרַאי", "לְכִלְאַיִם.", "לֹא", "יִלְבַּשׁ", "כִּלְאַיִם", "עַל", "גַּבֵּי", "עֲשָׂרָה", "אֲפִילוּ", "לִגְנוֹב", "אֶת", "הַמֶּכֶס."]

abbrev forbiddenMix (camel sheep : Nat) : Prop := camel ≤ sheep

theorem textualCase (c s : Nat) :
    ((words.drop 29).take 5 = ["אִם", "רוֹב", "מִן", "הַגְּמָלִים", "מוּתָּר."]) ∧
    (s < c → ¬ forbiddenMix c s) := by
  refine ⟨by decide, ?_⟩
  unfold forbiddenMix
  omega

theorem consequence (c s : Nat) :
    ((words.drop 39).take 3 = ["מֶחֱצָה", "לְמֶחֱצָה", "אָסוּר."]) ∧
    (c = s → forbiddenMix c s) := by
  refine ⟨by decide, ?_⟩
  unfold forbiddenMix
  omega

end Talmud.CamelAndSheepWoolMixture
