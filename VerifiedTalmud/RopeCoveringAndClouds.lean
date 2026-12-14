import VerifiedTalmud.Catalog
/-! 1:5:3–4. A true flag marks ropes of flax, a false flag ropes of bast. A true flag marks Rabbi Yoḥanan, a false flag Rabbi Shimon ben Lakish, as Rabbi Tanḥuma pairs each with his source. -/
namespace Talmud.RopeCoveringAndClouds
open Catalog

def paragraph3 : List String := ["רִבִּי", "בָּא", "חִינְנָא", "בַּר", "שֶׁלֶמְיָא", "רַב", "יִרְמְיָה", "בְשֵׁם", "רַב.", "סִיכְּכָהּ", "בִּשְׁלַבִּיּוֹת", "(כְּשֵׁירָה)", "[פְּסוּלָה].", "בִּזְכָרִים", "כְּשֵׁירָה.", "בִּנְקֵיבוֹת", "פְּסוּלָה.", "סִיכְּכָהּ", "בָּאֲנִיצֵי", "פִשְׁתָּן", "פְּסוּלָה.", "בְּהוּצֲנֵי", "פִשְׁתָּן", "כְּשֵׁירָה.", "סִיכְּכָהּ", "בַּחֲבָלִים.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "כְּשֵׁירָה.", "וְאִית", "תַּנָּיֵי", "תַנֵּי.", "פְּסוּלָה.", "מָאן", "דָּמַר.", "כְּשֵׁירָה.", "בַּחֲבָלִים", "שֶׁלְסִיב.", "וּמָאן", "דָּמַר.", "פְּסוּלָה.", "בַּחֲבָלִים", "שֶׁלְפִּשְׁתָּן."]
def paragraph4 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "כָּתוּב", "בְּאָסְפְּךָ", "מִגָּרְנְךָ", "וּמִיִּקְבֶךָ.", "מִפְּסוֹלֶת", "שֶׁבַּגּוֹרֶן", "וְשֶׁבַּיֶּקֶב", "אַתְּ", "עוֹשֶׂה", "לָךְ", "סְכַךְ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "וְאֵיד", "יַעֲלֶה", "מִן", "הָאָרֶץ.", "אָמַר", "רִבִּי", "תַנְחוּמָה.", "דֵּין", "כְּדַעְתֵּיהּ", "וְדֵין", "כְּדַעְתֵּיּהּ.", "רִבִּי", "יוֹחָנָן", "דּוּ", "אָמַר.", "עֲנָנִים", "מִלְּמַעֲלָה", "הָיוּ.", "דּוּ", "יְלִיף", "לָהּ", "מֵאָסְפְּךָ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "עֲנָנִים", "מִלְּמַטָּן", "הָיוּ.", "דּוּ", "יְלִיף", "לָהּ", "מֵעֲנָנִים.", "אָמַר", "רִבִּי", "אַבִּין.", "דֵּין", "כְּדַעְתֵּיהּ", "וְדֵין", "כְּדַעְתֵּיהּ.", "רִבִּי", "יוֹחָנָן", "דּוּ", "מְדַמֵּי", "לָהּ", "בִּמְשַׁלֵּחַ", "לַחֲבֵירוֹ", "חָבִית", "וְקַנְקַנָּהּ.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דּוּ", "מְדַמֵּי", "לָהּ", "כָּהֵן", "דַּאֲמַר", "לְחַבְרֵיהּ.", "שְׁלַח", "קּוּפַּתָּךְ", "וְסַב", "לָךְ", "חִיטִּין."]

def words : List String := paragraph3 ++ paragraph4
abbrev ropeValid (flax : Bool) := !flax
abbrev fromAbove (yohanan : Bool) := yohanan

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 7).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 46).take 1 = ["יוֹחָנָן."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 59).take 3 = ["שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 69).take 1 = ["תַנְחוּמָה."]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 37).take 2 = ["בַּחֲבָלִים", "שֶׁלְסִיב."] ∧
     (words.drop 42).take 2 = ["בַּחֲבָלִים", "שֶׁלְפִּשְׁתָּן."]) ∧
    (ropeValid f = true ↔ f = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-tanhuma-b-abba» = true ∧
     (words.drop 78).take 3 = ["עֲנָנִים", "מִלְּמַעֲלָה", "הָיוּ."] ∧
     (words.drop 90).take 3 = ["עֲנָנִים", "מִלְּמַטָּן", "הָיוּ."]) ∧
    (fromAbove y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.RopeCoveringAndClouds
