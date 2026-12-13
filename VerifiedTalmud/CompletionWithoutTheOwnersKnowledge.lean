import VerifiedTalmud.Catalog
/-! 5:3:4. Holding ordinary completion with consent fixed, the two readings differ precisely when another person has completed the heap without its owner’s knowledge. For a completed heap, adding consent changes only the test attributed to Reish Lakish. -/
namespace Talmud.CompletionWithoutTheOwnersKnowledge
open Catalog

def words : List String := ["הַמְמָרֵחַ", "כְּרִיּוֹ", "שֶׁל", "חֲבֵירוֹ", "שֶׁלֹּא", "מִדַּעְתּוֹ.", "רִבִּי", "יוֹחָנָן", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "יוֹחָנָן", "אָמַר", "נִטְבַּל.", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "לֹא", "נִטְבַּל.", "מָתִיב", "רִבִּי", "יוֹחָנָן", "לְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "וְהָא", "תַנִּינָן", "וְכֵן", "נָשִׁים", "שֶׁנָּתְנוּ", "לְנַחְתּוֹם", "לַעֲשׂוֹת", "לָהֶן", "שְׂאוֹר", "אִם", "אֵין", "בְּשֶׁל", "אַחַת", "מֵהֶן", "כְּשִׁיעוּר", "פְּטוּרָה", "מִן", "הַחַלָּה.", "וְאִם", "בְּשֶׁל", "כּוֹלְהֶן", "כְּשִׁיעוּר.", "אָמַר", "לֵיהּ", "שֶׁכֵּן", "הָעוֹשֶׂה", "עִיסָּה", "עַל", "מְנָת", "לְחַלְּקָהּ", "עִיסָּה", "פְטוּרָה", "מִן", "הַחַלָּה.", "וְהָתַנִּינָן", "נַחְתּוֹם", "שֶׁעָשָׂה", "שְׂאוֹר", "לְחַלֵּק", "חַיָיב", "בְּחַלָּה.", "אָמַר", "לוֹ", "לֹא", "תְתִיבֵינִי", "נַחְתּוֹם.", "נַחְתּוֹם", "לֹא", "בְדַעְתּוֹ", "הַדָּבָר", "תָּלוּי", "בְּדַעַת", "הַלְּקוּחוֹת", "הַדָּבָר", "תָּלוּי", "שֶׁמָּא", "יִמְצָא", "לְקוּחוֹת", "וְיִטְבּוֹל", "מִיָּד.", "אָמַר", "לֵיהּ", "וְהָא", "תַנֵּי", "חוֹרְרֵי", "נְמָלִים", "שֶׁלָּנוּ", "בְּצַד", "עֲרֵימָה", "הַחַיֶיבֶת", "הֲרֵי", "אֵילּוּ", "חַיָיבִין.", "הָא", "בְצַד", "עֲרֵימָה", "פְטוּרָה", "פְּטוּרִין.", "אָמַר", "רִבִּי", "יוֹנָה", "אָמַר", "רִבִּי", "אַבָּהוּ", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן", "מִשּׁוּם", "יִיאוּשׁ.", "שְׁמוּאֵל", "בַּר", "אַבָּא", "אָמַר", "וְהֵן", "שֶׁגִּירְרוּ", "רָאשֵׁי", "שִׁיבֳּלִין."]

def fixed (completed consent yohanan : Bool) := completed && (consent || yohanan)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 8).take 4 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ."]) else
  false

theorem textualCase (c k : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 6 = ["הַמְמָרֵחַ", "כְּרִיּוֹ", "שֶׁל", "חֲבֵירוֹ", "שֶׁלֹּא", "מִדַּעְתּוֹ."] ∧
     (words.drop 12).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר", "נִטְבַּל."] ∧
     (words.drop 16).take 7 = ["וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר", "לֹא", "נִטְבַּל."]) ∧
    (fixed c k true ≠ fixed c k false ↔ c = true ∧ k = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases k <;> decide

theorem consequence (y : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 4).take 2 = ["שֶׁלֹּא", "מִדַּעְתּוֹ."] ∧
     (words.drop 21).take 2 = ["לֹא", "נִטְבַּל."]) ∧
    (fixed true true y ≠ fixed true false y ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.CompletionWithoutTheOwnersKnowledge
