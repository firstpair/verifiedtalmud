import VerifiedTalmud.Catalog
/-! 12:1:4. Yose’s analogy leaves earnings with her husband, the promisor’s son. The first two coordinates record the support obligation and the husband’s claim. The last coordinate tracks her agreement to come for the promised support. The payment provision preserves support even when she declines. -/
namespace Talmud.SupportAndTheDaughtersEarnings
open Catalog

def words : List String := ["תַּמָּן", "תַּנִּינָן.", "בְּנָן", "נוּקְבָּן", "דְּיֶהֱווֹן", "לֵיכִי", "מִינַאי", "יְהוֹן", "יָתְבָן", "בְּבֵיתִי", "וּמִיתְזְנָן", "מִנִּיכְסַיי.", "וְתַנֵּי", "עֲלָהּ.", "וּמִתְכַּסְיָין", "בִּכְסוּתִי.", "מַעֲשֵׂה", "יְדֵי", "הַבַּת", "שֶׁל", "מִי.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "נִישֵּׂאת.", "הַבַּעַל", "חַיָיב", "בִּמְזוֹנוֹתֶיהָ", "וְהֵן", "נוֹתְנִין", "לָהּ", "דְּמֵי", "מְזוֹנוֹת.", "הָדָא", "אָמְרָה.", "זָנָהּ", "וּמַעֲשֵׂה", "יָדֶיהָ", "שֶׁלְּבַעֲלָהּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "הָדָא", "אָמְרָה.", "פָּסַק", "לָזוּן", "כַּלָּתוֹ", "זָנָהּ", "וּמַעֲשֵׂה", "יָדֶיהָ", "שֶׁלִּבְנוֹ.", "הוּא", "רוֹצֶה", "שֶׁתָּבוֹא", "אֶצְלוֹ", "וְהִיא", "אֵינָהּ", "רוֹצָה.", "הַדִין", "עִמָּהּ.", "דְּתַנִּינָן.", "וְהֵן", "נוֹתְנִין", "לָהּ", "דְּמֵי", "מְזוֹנוֹת.", "חָלַת", "כְּמִי", "שֶׁנִּישֵּׂאת.", "מֵתָה", "כְמִי", "שֶׁנִּישֵּׂאת.", "מֵתָה", "כְּבָר", "מֵתָה."]

abbrev arrangement (promised wantsResidence : Bool) := (promised, true, promised && wantsResidence)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 40).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 44).take 7 = ["פָּסַק", "לָזוּן", "כַּלָּתוֹ", "זָנָהּ", "וּמַעֲשֵׂה", "יָדֶיהָ", "שֶׁלִּבְנוֹ."]) ∧
    ((arrangement true r).1 = true ∧ (arrangement true r).2.1 = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence  :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 51).take 9 = ["הוּא", "רוֹצֶה", "שֶׁתָּבוֹא", "אֶצְלוֹ", "וְהִיא", "אֵינָהּ", "רוֹצָה.", "הַדִין", "עִמָּהּ."] ∧
     (words.drop 28).take 5 = ["וְהֵן", "נוֹתְנִין", "לָהּ", "דְּמֵי", "מְזוֹנוֹת."]) ∧
    (arrangement true false = (true,true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.SupportAndTheDaughtersEarnings
