import VerifiedTalmud.Catalog
/-! 5:4:2. With the subsequent act in the passage fixed, Rabbi Yose’s priest case supplies an alternative exactly where the proposed appeal to Rabbi Akiva is unavailable and the levir is a priest. The flags track explanations, not identical legal outcomes. Among the two offered resolutions, exactly one applies precisely when the two premises differ in truth value. -/
namespace Talmud.TwoResolutionsAfterHalitzah
open Catalog

def words : List String := ["הלכה:", "חָלַץ", "וְעָשָׂה", "מַאֲמָר", "כול׳.", "אַף", "עַל", "פִּי", "שֶׁאָמְרוּ.", "אֵין", "חֲלִיצָה", "אַחַר", "חֲלִיצָה.", "אֲבָל", "בִּיאָה", "שֶׁלְּאַחַר", "חֲלִיצָה", "פּוֹסְלָתָהּ", "מִן", "הַכְּהוּנָּה.", "בְּלֹא", "כָּךְ", "אֵינָהּ", "פְּסוּלָה", "מַן", "הַכְּהוּנָּה.", "אֶלָּא", "פְּסוּלָה", "מִלּוֹכַל", "בִּתְרוּמָה.", "הַבָּא", "עַל", "חֲלוּצָתוֹ", "חֲלוּצָתוֹ", "פְּסֻלָה", "מִלֹּאכַל", "בִּתְרוּמָה.", "אֶלָּא", "בְּשֶׁבָּאוּ", "אֶחָיו", "עָלֶיהָ.", "נִיחָא", "כְּמָאן", "דָּמַר.", "הוּא", "אֵינוֹ", "חַיָיב", "עַל", "חֲלוּצָה", "וְהָאַחִין", "חַיָיבִין", "עַל", "חֲלוּצָה.", "בְּרָם", "כְּמָאן", "דָּמַר.", "בֵּין", "הוּא", "בֵין", "אַחִין", "אֵינָן", "חַיָיבִין", "עַל", "חֲלוּצָה.", "אֶלָּא", "כְּשֶׁבָּא", "עַל", "הַצָּרָה.", "נִיחָא", "כְּמָאן", "דָּמַר.", "הַכֹּל", "מוֹדִין", "בַּצָּרָה", "שֶׁהוּא", "חַיָיב.", "בְּרָם", "כְּמָאן", "דָּמַר.", "הוּא", "אֵינוֹ", "חַיָיב", "לֹא", "עַל", "חֲלוּצָה", "וְלֹא", "עַל", "הַצָּרָה.", "אֶלָּא", "כְּשֶׁבָּאוּ", "אַחִין", "עָלֶיהָ.", "נִיחָא", "כְּמָאן", "דָּמַר", "בֵּין", "הוּא", "בֵין", "אַחִין", "אֵינָן", "חַיָיבִין", "עַל", "הַחֲלוּצָה", "אֲבָל", "חַיָיבִין", "עַל", "הַצָּרָה.", "בְּרָם", "כְּמָאן", "דָּמַר.", "בֵּין", "הוּא", "בֵין", "אַחִין", "אֵינָן", "חַיָיבִין", "לֹא", "עַל", "הַחֲלוּצָה", "וְלֹא", "עַל", "הַצָּרָה.", "אֶלָּא", "כְּרִבִּי", "עֲקִיבָה.", "דְּרִבִּי", "עֲקִיבָה", "אוֹמֵר.", "יֵשׁ", "מַמְזֵר", "בַּחֲלוּצָה.", "אָמַר", "רִבִּי", "יוֹסֵי.", "תִּיפְתָּר", "שֶׁהָיָה", "יְבָמָהּ", "כֹּהֵן", "וּבָא", "עָלֶיהָ", "וְחִילְּלָהּ."]

def route (akiva priest : Bool) := akiva || priest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-akiva» then decide ((words.drop 125).take 2 = ["דְּרִבִּי", "עֲקִיבָה"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 132).take 2 = ["רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (a p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 128).take 3 = ["יֵשׁ", "מַמְזֵר", "בַּחֲלוּצָה."] ∧
     (words.drop 134).take 7 = ["תִּיפְתָּר", "שֶׁהָיָה", "יְבָמָהּ", "כֹּהֵן", "וּבָא", "עָלֶיהָ", "וְחִילְּלָהּ."]) ∧
    (route a p ≠ a ↔ a = false ∧ p = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem consequence (a p : Bool) :
    (inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 122).take 3 = ["אֶלָּא", "כְּרִבִּי", "עֲקִיבָה."] ∧
     (words.drop 135).take 6 = ["שֶׁהָיָה", "יְבָמָהּ", "כֹּהֵן", "וּבָא", "עָלֶיהָ", "וְחִילְּלָהּ."]) ∧
    ((route a p = true ∧ ¬(a = true ∧ p = true)) ↔ a ≠ p) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

end Talmud.TwoResolutionsAfterHalitzah
