import VerifiedTalmud.Catalog
/-! 4:2:4. Among the four categories tested, only the minor commandment distinguishes the two settings. The three expressly named exceptions remain outside the concession in both. The concession in this reported rule requires a private setting and exclusion of each of the three named categories. Neither condition alone suffices. -/
namespace Talmud.PrivateAndPublicCasesAtLod
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יַעֲקֹב", "בַּר", "זַבְדִּי", "קוֹמֵי", "רִבִּי", "אַבָּהוּ", "לֹא", "כֵן", "אָמַר", "רִבִּי", "זְעִירָא", "וְרִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי", "רִבִּי", "יִרְמְיָה", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק", "נִמְנוּ", "בַּעֲלִיַית", "בֵּית", "לִבְזָה", "בְּלוֹד.", "עַל", "כָּל", "הַתּוֹרָה", "מְנַיִין", "אִם", "יֹאמַר", "גוֹי", "לְיִשְׂרָאֵל", "לַעֲבוֹר", "עַל", "אַחַת", "מִכָּל", "מִצְוֹת", "הָאֲמוּרוֹת", "בַּתּוֹרָה", "חוּץ", "מֵעֲבוֹדָה", "זָרָה", "וְגִילּוּי", "עֲרָיוֹת", "וּשְׁפִיכוּת", "דָּמִים", "יַעֲבוֹר", "וְלֹא", "יְיהָרֵג.", "הָדָא", "דְתֵימָר", "בֵּינוֹ", "לְבֵין", "עַצְמוֹ.", "אֲבָל", "בְּרַבִּים", "אֲפִילוּ", "מִצְוָה", "קַלָּה", "לֹא", "יִשְׁמַע", "לוֹ.", "כְּגוֹן", "לוּלִיָּינוּס", "וּפַּפּוֹס", "אָחִיו", "שֶׁנָּתְנוּ", "לָהֶן", "מַיִם", "בִּכְלִי", "זְכוּכִית", "צְבוּעָה", "וְלֹא", "קִיבְּלוּ", "מֵהֶן.", "אָמַר", "לֹא", "מִתְכַּוֵון", "מְשַׁמַּדַּתְכוֹן", "וְלָא", "אִתְכַּוֵון", "אֶלָּא", "מִיגְבֵּי", "אַרְנוֹנִין.", "כַּמָּה", "הֵן", "רַבִּים.", "רַבָּנִין", "דְּקֵיסָרִין", "אָמְרִין", "עֲשָׂרָה", "דִכְתִיב", "וְנִקְדַּשְתִּי", "בְּתוֹךְ", "בְּנֵי", "יִשְׂרָאֵל."]

inductive Case where | idolatry | forbiddenUnion | bloodshed | minor deriving DecidableEq
def concession (publicCase : Bool) (k : Case) := !publicCase && decide (k = .minor)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 20).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 16).take 2 = ["רִבִּי", "יַנַּאי"]) else
  if p = «rabbi-shimon-b-yehotsadak» then decide ((words.drop 23).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹצָדָק"]) else
  false

theorem textualCase (k : Case) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 47).take 7 = ["חוּץ", "מֵעֲבוֹדָה", "זָרָה", "וְגִילּוּי", "עֲרָיוֹת", "וּשְׁפִיכוּת", "דָּמִים"] ∧
     (words.drop 57).take 5 = ["הָדָא", "דְתֵימָר", "בֵּינוֹ", "לְבֵין", "עַצְמוֹ."] ∧
     (words.drop 62).take 8 = ["אֲבָל", "בְּרַבִּים", "אֲפִילוּ", "מִצְוָה", "קַלָּה", "לֹא", "יִשְׁמַע", "לוֹ."]) ∧
    (concession false k ≠ concession true k ↔ k = .minor) := by
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence (p : Bool) (k : Case) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-yehotsadak» = true ∧
     (words.drop 47).take 7 = ["חוּץ", "מֵעֲבוֹדָה", "זָרָה", "וְגִילּוּי", "עֲרָיוֹת", "וּשְׁפִיכוּת", "דָּמִים"] ∧
     (words.drop 62).take 8 = ["אֲבָל", "בְּרַבִּים", "אֲפִילוּ", "מִצְוָה", "קַלָּה", "לֹא", "יִשְׁמַע", "לוֹ."]) ∧
    (concession p k = true ↔ p = false ∧ k ≠ .idolatry ∧ k ≠ .forbiddenUnion ∧ k ≠ .bloodshed) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases k <;> decide

end Talmud.PrivateAndPublicCasesAtLod
