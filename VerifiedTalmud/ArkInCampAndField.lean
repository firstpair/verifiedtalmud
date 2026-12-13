import VerifiedTalmud.Catalog
/-! 8:3:3. If the ark with Moses stays in camp and the other is away at the same instant, they cannot be one object under a single location assignment. The Sages place the exceptional departure in Eli’s time and reinterpret Saul’s request. A single ark can be present and absent at different times even though simultaneous opposite locations are impossible. -/
namespace Talmud.ArkInCampAndField
open Catalog

def words : List String := ["לְהוֹשִׁיעַ", "אֶתְכֶם.", "זֶה", "מַחֲנֶה", "הָאָרוֹן.", "וְיֵשׁ", "אוֹמְרִים", "זֶה", "הַשֵּׁם", "שֶׁהָיָה", "נָתוּן", "בָּאָרוֹן.", "דְּתַנֵּי.", "רִבִּי", "יוּדָה", "בֶן", "לָקִישׁ", "אוֹמֵר.", "שְׁנֵי", "אֲרוֹנוֹת", "הָיוּ", "מְהַלְּכִין", "עִם", "יִשְׂרָאֵל", "בַּמִּדְבָּר.", "אֶחָד", "שֶׁהָיְתָה", "הַתּוֹרָה", "נְתוּנָה", "בוֹ", "וְאֶחָד", "שֶׁהָיוּ", "שִׁיבְרֵי", "הַלּוּחוֹת", "מוֹנָחִין", "בְּתוֹכוֹ.", "זֶה", "שֶׁהָיְתָה", "הַתּוֹרָה", "נְתוּנָה", "בְתוֹכוֹ", "הָיָה", "נָתוּן", "בְּאֹהֶל", "מוֹעֵד.", "הָדָא", "הִִיא", "דִכְתִיב", "וַאֲרוֹן", "בְּרִית", "יי", "וּמֹשֶׁה", "לֹא", "מָשׁוּ", "מִקֶּרֶב", "הַמַּחֲנֶה.", "וְזֶה", "שֶׁהָיוּ", "שִׁבְרֵי", "הַלּוּחוֹת", "נְתוּנִין", "בְּתוֹכוֹ", "הָיָה", "נִכְנַס", "וְיוֹצֵא", "עִמָּהֶן.", "וְרַבָּנִן", "אָמְרֵי.", "אֶחָד", "הָיָה.", "וּפַעַם", "אַחַת", "יָצָא", "וּבִימֵי", "עֵלִי", "נִשְׁבָּה.", "קִרְיָיא", "מְסַיֵיעַ", "לָהֶן", "לָרַבָּנִין.", "אוֹי", "לָנוּ", "מִי", "יַצִּילֵינוּ", "מִיַּד", "הָאֱלֹהִים", "[הָאַדִּירִים]", "הָאֵלֶּה.", "מִילָּא", "דְלָא", "חָמוֹן", "מִן", "יוֹמֵיהוֹן.", "קִרְיָיא", "מְסַיֵיעַ", "לְרִבִּי", "יוּדָה", "בֶּן", "לָקִישׁ.", "וַיֹּאמֶר", "שָׁאוּל", "לָאֲחִיָּה", "הַגִּישָׁה", "אֲרוֹן", "הָאֱלֹהִים.", "וַהֲלֹא", "אָרוֹן", "בְּקִרְיַת", "יְעָרִים", "הָיָה.", "מַאי", "עָבְדִין", "לָהּ", "רַבָּנִין.", "הַגִּישָׁה", "אֵלַי", "הַצִּיץ.", "וּקְרָא", "מְסַיֵיעַ", "לְרִבִּי", "יוּדָה", "בֶּן", "לָקִישׁ.", "הָאָרוֹן", "וְיִשְׂרָאֵל", "וִיהוּדָה", "יוֹשְׁבִים", "בְּסוּכּוֹת.", "וַהֲלֹא", "אָרוֹן", "בְּצִיּוֹן", "הָיָה.", "מֶה", "עָבְדִין", "לָהּ", "רַבָּנִין.", "סְכָךְ", "שֶׁהָיָה", "בְקִירוּי.", "שֶׁאַדַּיִין", "לֹא", "נִבְנֶה", "בֵּית", "הַבְּחִירָה."]

def distributed (camp field : Nat) (atCamp : Nat → Bool) := atCamp camp = true ∧ atCamp field = false

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 51).take 1 = ["וּמֹשֶׁה"]) else
  if p = «eli» then decide ((words.drop 73).take 2 = ["וּבִימֵי", "עֵלִי"]) else
  if p = «king-saul» then decide ((words.drop 100).take 1 = ["שָׁאוּל"]) else
  false

theorem textualCase (x y : Nat) (location : Nat → Bool) :
    (inPassage «moses» = true ∧
     inPassage «eli» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 18).take 7 = ["שְׁנֵי", "אֲרוֹנוֹת", "הָיוּ", "מְהַלְּכִין", "עִם", "יִשְׂרָאֵל", "בַּמִּדְבָּר."] ∧
     (words.drop 48).take 8 = ["וַאֲרוֹן", "בְּרִית", "יי", "וּמֹשֶׁה", "לֹא", "מָשׁוּ", "מִקֶּרֶב", "הַמַּחֲנֶה."] ∧
     (words.drop 56).take 10 = ["וְזֶה", "שֶׁהָיוּ", "שִׁבְרֵי", "הַלּוּחוֹת", "נְתוּנִין", "בְּתוֹכוֹ", "הָיָה", "נִכְנַס", "וְיוֹצֵא", "עִמָּהֶן."]) ∧
    (distributed x y location → x ≠ y) := by
  refine ⟨by decide, ?_⟩
  intro h eq
  subst y
  unfold distributed at h
  exact Bool.noConfusion (h.1.symm.trans h.2)

theorem consequence (a b : Nat) :
    (inPassage «moses» = true ∧
     inPassage «eli» = true ∧
     inPassage «king-saul» = true ∧
     (words.drop 68).take 8 = ["אֶחָד", "הָיָה.", "וּפַעַם", "אַחַת", "יָצָא", "וּבִימֵי", "עֵלִי", "נִשְׁבָּה."] ∧
     (words.drop 99).take 6 = ["וַיֹּאמֶר", "שָׁאוּל", "לָאֲחִיָּה", "הַגִּישָׁה", "אֲרוֹן", "הָאֱלֹהִים."] ∧
     (words.drop 114).take 3 = ["הַגִּישָׁה", "אֵלַי", "הַצִּיץ."]) ∧
    ((∃ f : Nat → Bool, f a = true ∧ f b = false) ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  constructor
  · rintro ⟨f,ha,hb⟩ eq
    subst b
    simp [ha] at hb
  · intro ne
    exact ⟨fun t => decide (a = t), by simp, by simp [ne]⟩

end Talmud.ArkInCampAndField
