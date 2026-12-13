import VerifiedTalmud.Catalog
/-! 5:2:1. For arum that remained through the sabbatical year, Rabbi Eliezer and Rabbi Yehoshua disagree about an accounting precisely when the poor did not gather the leaves. Once the poor have gathered the leaves, neither opinion imposes a further reckoning. A requirement to settle therefore identifies both the view and the uncollected case. -/
namespace Talmud.GatheredLeavesAndThePoor
open Catalog

def words : List String := ["משנה:", "הַטּוֹמֵן", "אֶת", "הַלּוּף", "בַּשְּׁבִיעִית", "רִבִּי", "מֵאִיר", "אוֹמֵר", "לֹא", "יִפְחוֹת", "מִסְּאָתַיִם", "עַד", "גּוֹבַהּ", "שְׁלֹשָׁה", "טְפָחִים", "וְטֶפַח", "עָפָר", "עַל", "גַּבָּיו.", "וַחֲכָמִים", "אוֹמְרִים", "לֹא", "יִפְחוֹת", "מֵאַרְבָּעַת", "קַבִּין", "עַד", "גּוֹבַהּ", "טֶפַח", "וְטֶפַח", "עָפָר", "עַל", "גַּבָּיו", "וְטוֹמְנוֹ", "בִּמְקוֹם", "דְּרִיסַת", "הָאָדָם.", "לוּף", "שֶׁעָבְרָה", "עָלָיו", "שְׁבִיעִית", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "אִם", "לָקְטוּ", "הָעֲנִיִים", "אֶת", "עָלָיו", "לָקְטוּ", "וְאִם", "לָאו", "יַעֲשֶׂה", "חֶשְׁבּוֹן", "עִם", "הָעֲנִיִים.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר", "אִם", "לָקְטוּ", "הָעֲנִיִים", "אֶת", "עָלָיו", "לָקְטוּ", "וְאִם", "לָאו", "אֵין", "לָעֲנִיִים", "עִמּוֹ", "חֶשְׁבּוֹן.", "לוּף", "שֶׁל", "עֶרֶב", "שְׁבִיעִית", "שֶׁנִּכְנַס", "לַשְּׁבִיעִית.", "וְכֵן", "בְּצָלִים", "הַקַּיְצוֹנִים", "וְכֵן", "פּוּאָה", "שֶׁל", "עִידִית", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "עוֹקְרִין", "אוֹתָן", "בְּמַאֲרוּפוֹת", "שֶׁל", "עֵץ.", "וּבֵית", "הִלֵּל", "אוֹמְרִים", "בְּקַרְדּוּמוֹת", "שֶׁל", "מַתֶּכֶת.", "וּמוֹדִין", "בְּפוּאָה", "שֶׁל", "צְלָעוֹת", "שֶׁעוֹקְרִין", "אוֹתָן", "בְּקַרְדּוּמוֹת", "שֶׁל", "מַתֶּכֶת.", "מֵּאֵימָתַי", "מוּתָּר", "אָדָם", "לִיקַּח", "לוּף", "בְּמוֹצָאֵי", "שְׁבִיעִית", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "מִיַּד.", "וַחֲכָמִים", "אוֹמְרִים", "מִשֶּׁיִּרְבֶּה", "הֶחָדָשׁ."]

def settle (eliezer gathered : Bool) := eliezer && !gathered

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 40).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 55).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  false

theorem textualCase (g : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 43).take 12 = ["אִם", "לָקְטוּ", "הָעֲנִיִים", "אֶת", "עָלָיו", "לָקְטוּ", "וְאִם", "לָאו", "יַעֲשֶׂה", "חֶשְׁבּוֹן", "עִם", "הָעֲנִיִים."] ∧
     (words.drop 64).take 6 = ["וְאִם", "לָאו", "אֵין", "לָעֲנִיִים", "עִמּוֹ", "חֶשְׁבּוֹן."]) ∧
    (settle true g ≠ settle false g ↔ g = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

theorem consequence (e g : Bool) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     (words.drop 43).take 6 = ["אִם", "לָקְטוּ", "הָעֲנִיִים", "אֶת", "עָלָיו", "לָקְטוּ"] ∧
     (words.drop 55).take 3 = ["רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר"]) ∧
    (settle e true = false ∧ (settle e g = true → e = true ∧ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases g <;> decide

end Talmud.GatheredLeavesAndThePoor
