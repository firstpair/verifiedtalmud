import VerifiedTalmud.Catalog
/-! 7:2:23. He lists six acts (reaping, vintaging, olive picking, date cutting, uprooting, plucking), all liable as harvesting; one of them is harvesting itself, so five are derivatives. Rebbi Yose ben Rebbi Abun reports three liabilities for the single act; each is counted once. -/
namespace Talmud.SixWaysOfHarvesting
open Catalog

def words : List String := ["וְהַקּוֹצֵר.", "תַּנֵּי", "רִבִּי", "חִיָיא.", "הַקּוֹצֵר.", "הַבּוֹצֵר.", "הַמּוֹסֵק.", "הַגּוֹדֵד.", "הַתּוֹלֵשׁ.", "וְהָאוֹרֶה.", "כּוּלְּהֹן", "מִשּׁוּם", "קוֹצֵר.", "הָהֵן", "דְּגָזַז", "סְפוֹג", "גּוֹמִי", "קַרוֹלִין.", "חַיָיב", "מִשּׁוּם", "קוֹצֵר", "וּמִשּׁוּם", "נוֹטֵעַ.", "הָהֵן", "דְּגָזַז", "כּוּסְבָּר", "כָּרָתִין", "כַּרַפְס", "גַּרְגָּר", "טְרִיקְסִימוֹן", "בְּשׁוּמִין", "נַעְנַע", "חַיָיב", "מִשּׁוּם", "קוֹצֵר", "וּמִשֵּׁם", "זוֹרֵעַ.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "הַנּוֹתֵן", "עֲצִיץ", "נָקוּב", "עַל", "גַּבֵּי", "עֲצִיץ", "נְקוּבָה", "חַיָיב", "עָלֶיהָ", "מִשֵּׁם", "קוֹצֵר", "וּמִשֵּׁם", "זוֹרֵעַ.", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "הַקּוֹצֵץ", "קוֹרַת", "שִׁקְמָה", "חַיָיב", "עָלֶיהָ", "מִשֵּׁם", "שָׁלשׁ.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "וְלֹא", "פְלִיגִין.", "הַקּוֹצְצָהּ", "חַיָיב", "מִשּׁוּם", "קוֹצֵר", "וּמִשֵּׁם", "זוֹרֵעַ.", "הַמּוֹחְקָהּ", "חַיָיב", "מִשּׁוּם", "מַכֶּה", "בְפַטִּישׁ.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרִין.", "הָדֵן", "דְּצַיָיד", "כַּוְורָא", "וְכָל", "דָּבָר", "שֶׁאַתָּה", "מַבְדִּילוֹ", "מֵחַיּוֹתוֹ", "חַיָיב", "מִשּׁוּם", "קוֹצֵר."]

abbrev derivatives (listed main : Nat) : Nat := listed - main
abbrev counts (a b c : Nat) : Nat := a + b + c

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya» then decide ((words.drop 1).take 3 = ["תַּנֵּי", "רִבִּי", "חִיָיא."]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 37).take 5 = ["רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "בְּשֵׁם"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 43).take 4 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "הַנּוֹתֵן"]) else
  false

theorem textualCase (l m : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 5 = ["הַקּוֹצֵר.", "הַבּוֹצֵר.", "הַמּוֹסֵק.", "הַגּוֹדֵד.", "הַתּוֹלֵשׁ."]) ∧
    (l = 6 → m = 1 → derivatives l m = 5) := by
  refine ⟨by decide, ?_⟩
  unfold derivatives
  omega

theorem consequence (a b c : Nat) :
    (inPassage «rabbi-chiyya» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 68).take 5 = ["הַקּוֹצֵץ", "קוֹרַת", "שִׁקְמָה", "חַיָיב", "עָלֶיהָ"]) ∧
    (a = 1 → b = 1 → c = 1 → counts a b c = 3) := by
  refine ⟨by decide, ?_⟩
  unfold counts
  omega

end Talmud.SixWaysOfHarvesting
