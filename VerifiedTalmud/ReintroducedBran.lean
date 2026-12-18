import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog

/-!
SOURCE: Jerusalem Talmud Challah 2:3:1-4. Bar Lolita reports the view that the returned-bran rule is common ground. The mishna measures five quarters and distinguishes the normal mixture.
MODEL: Count grain and retained bran in quarters. Returned bran does not help reach five. Compare with counting the whole mixture.
-/
namespace Talmud.ReintroducedBran
open Catalog

def test (v : Person) (grain retained restored : Nat) := v=«bar-lolita» ∧ 5≤grain+retained ∧ 5≤grain+retained+restored

def attribution1 : List String := ["משנה:", "הַמַּפְרִישׁ", "חַלָּתוֹ", "קֶמַח", "אֵינָהּ", "חַלָּה", "וְגֶזֶל", "בְּיַד", "כֹּהֵן.", "הָעִיסָּה", "עַצְמָהּ", "חַיֶיבֶת", "בַּחַלָּה.", "וְהַקֶּמַח", "אִם", "יֵשׁ", "בּוֹ", "כְּשִׁיעוּר", "חַיֶיבֶת", "בְּחַלָּה", "וַאֲסוּרָה", "לַזָּרִים", "דִּבְרֵי", "רִבִּי", "יְהוֹשֻׁעַ.", "אָמְרוּ", "לוֹ", "מַעֲשֶׂה", "וּקְפָשָׁהּ", "זָקֵן", "זָר", "אָמַר", "לָהֶן", "אַף", "הוּא", "קִלְקֵל", "לְעַצְמוֹ", "וְתִקֵּן", "לָאַחֵר.", "חֲמֵשֶׁת", "רְבָעִים", "קֶמַח", "חַיָיבִין", "בְּחַלָּה", "הֵן", "וְסוּבָּן", "וּמוּרְסְנָן", "חֲמֵשֶׁת", "רְבָעִים", "חַיָיבִין.", "נִיטָּל", "מוּרְסְנָן", "מִתּוֹכָן", "וְחָזַר", "לְתוֹכָן", "הֲרֵי", "אֵלּוּ", "פְטוּרִין.", "שִׁיעוּר", "הַחַלָּה", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה.", "הָעוֹשֶׂה", "עִיסָּה", "לְעַצְמוֹ", "וְהָעוֹשֶׂה", "לְמִשְׁתֶּה", "בְנוֹ", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה.", "נַתְתּוֹם", "שֶׁהוּא", "עוֹשֶׂה", "לִמְכּוֹר", "לַשּׁוּק", "וְכֵן", "הָאִשָּׁה", "שֶׁהִיא", "עוֹשָׂה", "לִמְכּוֹר", "בַּשּׁוּק", "אֶחָד", "מֵאַרְבָּעִים", "וּשְׁמוֹנָה.", "נִיטְמֵאת", "עִיסָּה", "שׁוֹגֶגֶת", "אוֹ", "אֲנוּסָה", "אֶחָד", "מֵאַרְבָּעִים", "וּשְׁמוֹנָה", "נִטְמֵאת", "מֵזִידָה", "אֶחָד", "מֵעֶשְׂרִים", "וְאַרְבָּעָה", "כְּדֵי", "שֶׁלֹּא", "יְהֵא", "חוֹטֵא", "נִשְׂכָּר.", "רִבִּי", "לִיעֶזֶר", "אוֹמֵר", "נִיטֶּלֶת", "מִן", "הַטָּהוֹר", "עַל", "הַטָּמֵא", "כֵּיצַד", "עִיסָּה", "טְהוֹרָה", "וְעִיסָּה", "טְמֵיאָה", "נוֹטֵל", "כְּדֵי", "חַלָּה", "מֵעִיסָּה", "שֶׁלֹּא", "הוּרְמָה", "חַלָּתָהּ", "וְנוֹתֵן", "פָּחוֹת", "מִכְּבֵיצָה", "בְּאֶמְצַע", "כְּדֵי", "שֶׁיִּטּוֹל", "מִן", "הַמּוּקָּף.", "וַחֲכָמִים", "אוֹסְרִין."]
def attribution3 : List String := ["רִבִּי", "אִימִּי", "בְשֵׁם", "רִבִּי", "יַנַּאי", "קַב", "טִיבֵּרָנִי", "חַיָיב", "בְּחַלָּה.", "חַד", "חֲלִיטָר", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן", "אָמַר", "אֵיזִיל", "עֲבִיד", "אַרְבַּע", "וּפְלִיג.", "וְיֹאמַר", "לֵיהּ", "תְּלָתָא", "וּפְלִיג.", "אָמַר", "רִבִּי", "זְעִירָא", "קַבַּיָיא", "בְּאַתְרֵיהוֹן", "רוֹבְעַיָּא", "אִזְדָּרְעוּן", "וְיֹאמַר", "לֵיהּ", "חֲמִשָּׁה", "פָּרָא", "צִיבְחָד.", "שֶׁלֹּא", "יָבוֹא", "לִידֵי", "סָפֵק", "חִיּוּב", "חַלָּה."]
def attribution4 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "דֶּרֶךְ", "עִיסָּה", "שָׁנוּ.", "אָמַר", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "דְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "הִיא.", "דְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "אוֹמֵר", "לְעוֹלָם", "אֵינָהּ", "חַיֶיבֶת", "בַּחַלָּה", "עַד", "שֶׁיְּהֵא", "בָהּ", "דָּגָן", "כְּשִׁיעוּר.", "תַּלְמִידוֹי", "דְּרִבִּי", "חִיָיה", "רוֹבָא", "בַּר", "לוֹלִיתָא", "בְּשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "דִּבְרִי", "הַכֹּל", "הִיא.", "אָמַר", "רִבִּי", "מָנָא", "אַף", "עַל", "גַּב", "דְּלֹא", "אָמַר", "רִבִּי", "יוֹסֵי", "רִבִּי", "הָדָא", "מִילְתָא", "אָמַר", "דִּכְוָותָהּ", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "דֶּרֶךְ", "עִיסָּה", "שָׁנוּ.", "וְכָאן", "מִּכֵּיוָן", "שֶׁנִּיטָּל", "מוּרְסְנָן", "וְחָזַר", "לְתוֹכָן", "אֵין", "זֶה", "דֶּרֶךְ", "עִיסָּה."]

def participant (p : Person) : Bool :=
  if p = «rabbi-yehoshua-b-hananyah» then decide ((attribution1.drop 23).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((attribution1.drop 104).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-ammi» then decide ((attribution3.drop 0).take 2 = ["רִבִּי", "אִימִּי"]) else
  if p = «rabbi-yannai» then decide ((attribution3.drop 3).take 2 = ["רִבִּי", "יַנַּאי"]) else
  if p = «rav-zera» then decide ((attribution3.drop 24).take 2 = ["רִבִּי", "זְעִירָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((attribution4.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((attribution4.drop 7).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((attribution4.drop 11).take 5 = ["דְּרַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל", "הִיא."]) else
  if p = «rabbi-chiyya» then decide ((attribution4.drop 31).take 3 = ["דְּרִבִּי", "חִיָיה", "רוֹבָא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((attribution4.drop 37).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «mana-pupil-of-yose» then decide ((attribution4.drop 45).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((attribution4.drop 52).take 3 = ["רִבִּי", "יוֹסֵי", "רִבִּי"]) else
  false

theorem criterion (g r b : Nat) :
    (participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «mana-pupil-of-yose» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    ((5≤g+r+b ∧ ¬test «bar-lolita» g r b) ↔ g+r<5 ∧ 5-(g+r)≤b) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

theorem boundary (g r b k : Nat) (h : k≤r) (t : test «bar-lolita» g r b) :
    (participant «rabbi-yehoshua-b-hananyah» = true ∧
     participant «rabbi-eliezer-b-hyrcanus» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rav-zera» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabban-shimon-b-gamliel-(ii)» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yehoshua-b-levi» = true ∧
     participant «mana-pupil-of-yose» = true ∧
     participant «rabbi-yose-b-zevida» = true) ∧
    (¬test «bar-lolita» g (r-k) (b+k) ↔ g+r-5<k) := by
  refine ⟨by decide, ?_⟩
  simp [test] at * <;> grind

end Talmud.ReintroducedBran
