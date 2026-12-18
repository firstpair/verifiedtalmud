import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:5:14. The flags mark a precedent from before the giving of the Torah and a verse that itself commands seven days. Rebbi Jacob bar Aḥa in Rebbi Ze‘ira’s name brings such a verse from the Tent of Meeting. Genesis 7:10: after seven days the waters of the flood came. Counting from the day God began to watch over His world, the flood came on day start + 7. -/
namespace Talmud.SevenDaysWatchedOverTheWorld
open Catalog

def words : List String := ["מְנַיִין", "לָאֵבֶל", "מִן", "הַתּוֹרָה", "שִׁבְעָה.", "וַיַּעַשׂ", "לְאָבִיו", "אֵבֶל", "שִׁבְעַת", "יָמִים.", "וּלְמֵידִין", "דָּבָר", "קוֹדֶם", "לְמַתַּן", "תּוֹרָה.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "זְעוּרָא", "שָׁמַע", "לָהּ", "מִן", "הָדָא.", "וּפֶתַח", "אוֹהֶל", "מוֹעֵד", "תֵּשְׁבוּ", "יוֹמָם", "וָלַיְלָה", "שִׁבְעַת", "יָמִים", "וּשְׁמַרְתֶּם", "אֶת", "מִשְׁמֶרֶת", "מִשְׁכַּן", "יי.", "כְּשֵׁם", "שֶׁשִּׁימֵּר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "עַל", "עוֹלָמוֹ", "שִׁבְעָה.", "כָּךְ", "אַתֵּם", "שִׁמְרוּ", "עַל", "אֲחֵיכֶם", "שִׁבָעָה.", "וּמְנַיִין", "שֶׁשִּׁימֵּר", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "עַל", "עוֹלָמוֹ", "שִׁבְעָה.", "וַיְהִי", "לְשִׁבְעַת", "הַיָּמִים", "וּמֵי", "הַמַּבּוּל", "הָיוּ", "עַל", "הָאָרֶץ.", "ומִּתְאַבְּלִין", "קוֹדֶם", "שֶׁיָּמוּת", "הַמֵּת.", "אֶלָּא", "בָשָׂר", "וָדָם", "שֶׁאֵינוֹ", "יוֹדֵעַ", "מֶה", "עָתִיד", "לִהְיוֹת", "אֵינוֹ", "מִתְאַבֵּל", "עַד", "שֶׁיָּמוּת", "הַמֵּת.", "אֲבָל", "הַקָּדוֹשׁ", "בָּרוּךְ", "הוּא", "שֶׁהוּא", "יוֹדֵעַ", "מֶה", "עָתִיד", "לִהְיוֹת", "שִׁימֵּר", "עַל", "עוֹלָמוֹ", "תְּחִילָּה.", "אִית", "דְּבָעֵי", "מֵימַר.", "אֵילּוּ", "שִׁבְעַת", "יְמֵי", "אֲבְלוֹ", "שֶׁלְמְתוּשֶׁלַח", "הַצַּדִּיק.", "אָמַר", "רִבִּי", "הוֹשַׁעְיָה.", "כִּי", "שְׁמֶן", "מִשְׁחַת", "יי", "עֲלֵיכֶם.", "כְּשֵׁם", "שֶׁנִּתְרַוִּיתֶם", "בְּשֶׁמֶן", "הַמִּשְׁחָה", "כָּל", "שִׁבְעָה.", "כָּךְ", "אַתֶּם", "שִׁמְרוּ", "עַל", "אֲחֵיכֶם", "כָּל", "שִׁבְעָה.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "אַל", "נָא", "תְהִי", "כַּמֵּת.", "תִּסָּגֵר.", "מַה", "יְמֵי", "הַמֵּת", "שִׁבְעָה", "אַף", "יְמֵי", "הֶסְגֵּר", "שִׁבְעָה.", "חַד", "בִּרְבִּי", "אֲמַר", "הָדָא", "דְרִבִּי", "יוֹחָנָן", "קוֹמֵי", "דְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "וְלָא", "קְבִיל", "עֲלוֹי.", "אֲמַר.", "הָכָא", "עֲבַד", "לָהּ", "לְהֶסְגֵּר.", "וְהָכָא", "הוּא", "עֲבַד", "לְהֶחְלֵט.", "דְּאָמַר", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּיי.", "אַל", "נָא", "תְהִי", "כַּמֵּת.", "מַה", "יְמֵי", "הַמֵּת", "אֵינָן", "עוֹלִין.", "אַף", "יְמֵי", "הֶחְלֵט", "אֵינָן", "עוֹלִין.", "רִבִּי", "יִרְמְיָה", "וְרִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "אַבָּהוּ", "רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "וַיִּתְּמוּ", "יְמֵי", "בְכִי", "אֵבֶל", "מֹשֶׁה.", "יְמֵי", "שִׁבְעָה.", "בְכִי", "שְׁנֵיִם.", "אֵבֶל", "שְׁלֹשִׁים.", "וְאִית", "דִּמְחַלְּפִין.", "יְמֵי", "שְׁנֵיִם.", "בְכִי", "שִׁבְעָה.", "אֵבֶל", "שְׁלֹשִׁים.", "רִבִּי", "יוֹסֵה", "רִבִּי", "חִיָיה", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ.", "רִבִּי", "יוֹנָה", "וְרִבִּי", "חִיָיה", "וְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בְּשֵׁם", "רִבִּי", "יוּדָן", "נְשִׂיָיא.", "וְהָפַכְתִּי", "חַגֵּיכֶם", "לְאֵבֶל.", "מַה", "יְמֵי", "הַחַג", "שִׁבְעָה.", "אַף", "יְמֵי", "הָאֵבֶל", "שִׁבְעָה.", "אָמַר", "רִבִּי", "אִמִּי", "לְרִבִּי", "חִיָיה", "בַּר", "בַּא.", "אוֹ", "מַה", "יְמֵי", "הַחַג", "שְׁמוֹנָה.", "אַף", "יְמֵי", "הָאֵבֶל", "שְׁמוֹנָה.", "אָמַר", "לֵיהּ.", "שְׁמִינִי", "רֶגֶל", "בִּפְנֵי", "עַצְמוֹ", "הוּא.", "אוֹ", "מַה", "הַעֲצֶרֶת", "יוֹם", "אֶחַד.", "אַף", "הָאֵבֶל", "יוֹם", "אֶחַד.", "אָמַר", "לֵיהּ.", "מִיכָּן", "לַשְּׁמוּעָה", "רְחוֹקָה.", "וְתַנֵּי", "כֵן.", "שְׁמוּעָה", "קְרוֹבָה", "יֵשׁ", "לָהּ", "שִׁבְעָה", "וּשְׁלוֹשִׁים.", "וּרְחוֹקָה", "אֵין", "לָהּ", "שִׁבְעָה", "וּשְׁלֹשִׁים."]

abbrev usableProof (beforeSinai explicitVerse : Bool) : Bool := !beforeSinai && explicitVerse
abbrev floodDay (start days : Nat) : Nat := start + days

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 16).take 4 = ["יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם"]) else
  if p = «rav-zera» then decide ((words.drop 20).take 2 = ["רִבִּי", "זְעוּרָא"]) else
  false


def participant (p : Person) : Bool :=
  if p = «joseph» then decide ((words.drop 5).take 2 = ["וַיַּעַשׂ", "לְאָבִיו"]) else
  if p = «jacob» then decide ((words.drop 6).take 2 = ["לְאָבִיו", "אֵבֶל"]) else
  if p = «metushelach» then decide ((words.drop 106).take 2 = ["שֶׁלְמְתוּשֶׁלַח", "הַצַּדִּיק."]) else
  if p = «rabbi-oshaya» then decide ((words.drop 109).take 2 = ["רִבִּי", "הוֹשַׁעְיָה."]) else
  if p = «rabbi-abahu» then decide ((words.drop 129).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 151).take 2 = ["דְרִבִּי", "יוֹחָנָן"]) else
  if p = «miriam» then decide ((words.drop 136).take 3 = ["תְהִי", "כַּמֵּת.", "תִּסָּגֵר."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 154).take 4 = ["דְרִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-yannai» then decide ((words.drop 174).take 2 = ["רִבִּי", "יַנַּיי."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 190).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 192).take 3 = ["וְרִבִּי", "חִיָיה", "בְשֵׁם"]) else
  if p = «rabbi-yose-b-chanina» then decide ((words.drop 201).take 4 = ["רִבִּי", "יוֹסֵי", "בֶן", "חֲנִינָה"]) else
  if p = «moses» then decide ((words.drop 213).take 2 = ["אֵבֶל", "מֹשֶׁה."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 229).take 2 = ["רִבִּי", "יוֹסֵה"]) else
  if p = «rabbi-yonah» then decide ((words.drop 238).take 2 = ["רִבִּי", "יוֹנָה"]) else
  if p = «yudan-patriarch-mourning» then decide ((words.drop 247).take 3 = ["רִבִּי", "יוּדָן", "נְשִׂיָיא."]) else
  if p = «amos» then decide ((words.drop 250).take 3 = ["וְהָפַכְתִּי", "חַגֵּיכֶם", "לְאֵבֶל."]) else
  if p = «rabbi-ammi» then decide ((words.drop 262).take 2 = ["רִבִּי", "אִמִּי"]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 264).take 4 = ["לְרִבִּי", "חִיָיה", "בַּר", "בַּא."]) else
  false

theorem textualCase (b e : Bool) :
    (participant «joseph» = true ∧
     participant «jacob» = true ∧
     participant «metushelach» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «miriam» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «moses» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «yudan-patriarch-mourning» = true ∧
     participant «amos» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 10).take 4 = ["וּלְמֵידִין", "דָּבָר", "קוֹדֶם", "לְמַתַּן"]) ∧
    (usableProof b e = true ↔ b = false ∧ e = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases b <;> cases e <;> decide

theorem consequence (s d : Nat) :
    (participant «joseph» = true ∧
     participant «jacob» = true ∧
     participant «metushelach» = true ∧
     participant «rabbi-oshaya» = true ∧
     participant «rabbi-abahu» = true ∧
     participant «rabbi-yochanan-b-napacha» = true ∧
     participant «miriam» = true ∧
     participant «rabbi-shimon-b-lakish» = true ∧
     participant «rabbi-yannai» = true ∧
     participant «rabbi-yirmeyah» = true ∧
     participant «rabbi-chiyya» = true ∧
     participant «rabbi-yose-b-chanina» = true ∧
     participant «moses» = true ∧
     participant «rabbi-yose-b-zevida» = true ∧
     participant «rabbi-yonah» = true ∧
     participant «yudan-patriarch-mourning» = true ∧
     participant «amos» = true ∧
     participant «rabbi-ammi» = true ∧
     participant «rabbi-chiyya-b-abba» = true) ∧
    ((inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-zera» = true ∧
     (words.drop 61).take 5 = ["וַיְהִי", "לְשִׁבְעַת", "הַיָּמִים", "וּמֵי", "הַמַּבּוּל"]) ∧
    (d = 7 → floodDay s d = s + 7)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  unfold floodDay
  omega

end Talmud.SevenDaysWatchedOverTheWorld
