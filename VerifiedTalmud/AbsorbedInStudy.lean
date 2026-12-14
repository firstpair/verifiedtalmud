import VerifiedTalmud.Catalog
/-! 5:1:19–20. The flags mark a spirit and a demon. Both fall under the verse. Code leaving the Shabbat boundary as 0 and the cloak slipping off as 1. The first report is bracketed in the printed text. -/
namespace Talmud.AbsorbedInStudy
open Catalog

def paragraph19 : List String := ["תַּנִּי", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "יוֹחָי", "וְרָאוּ", "כָל", "עַמֵּי", "הָאָרֶץ", "כִּי", "שֵׁם", "יי", "נִקְרָא", "עָלֶיךָ.", "כֹּל", "אֲפִילוּ", "רוּחוֹת", "אֲפִילוּ", "שֵׁידִים.", "רִבִּי", "יַנַּיי", "וְרִבִּי", "יוֹנָתָן", "הֲווּ", "מְטַיְילִין", "בְּאסלטין", "חַמְתּוּן", "חַד", "וְשָׁאַל", "בְּהוֹן", "אֲמַר", "לְהוֹן", "שְׁלַמְכוּן", "רִבַּיָיא.", "אָ‍מְרִין", "אֲפִילוּ", "תּוֹאַר", "חֲבֵרוּת", "אֵין", "עָלֵינוּ", "לְרָעָה."]
def paragraph20 : List String := ["[רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "מִיהֲגִי]", "בְּאוֹרַיְּתָא", "סַגִּין", "הֲוָה", "נְפִיק", "לֵיהּ", "לְבַר", "מִתְּחוּמָא", "דְּשַׁבָּתָא", "וְהוּא", "לָא", "יְדַע", "לְקַיֵּים", "מָה", "שֶׁנֶּאֱמַר", "בְּאַהֲבָתָהּ", "תִּשְׁגֶּה", "תָמִיד.", "רִבִּי", "יוּדָן", "בֵּי", "רִבִּי", "יִשְׁמָעְאֵל", "[מִיהֲגִי]", "בְּאוֹרַיְּתָא", "סַגִּין", "הֲוָות", "גוּלְתֵיהּ", "שְׁרָעָה", "מִינֵיהּ", "[וְהוּא", "לָא", "יְדַע", "לְקַיֵּים", "מָה", "שֶׁנֶּאֱמַר", "בְּאַהֲבָתָהּ", "תִּשְׁגֶּה", "תָמִיד.", "רִבִּי", "לְעָזָר", "בֵּירִבִי", "שִׁמְעוֹן", "מִיהֲגִי", "בְּאוֹרַיְּתָא", "סַגִּין", "הֲוָות", "גוּלְתֵיהּ", "שְׁרָעָה", "מִינֵיהּ]", "וַחֲכִינָא", "מִזְדַּהֲרָא", "לָהּ.", "אָ‍מְרִין", "לֵיהּ", "תַּלְמִידוֹי", "רִבִּי", "הָא", "גוּלְתֵךְ", "שְׁרִיעָה.", "אָמַר", "לוֹן", "וְלֵית", "הַהִיא", "רְשִׁיעָתָא", "זְהִירָא", "לָהּ."]

def words : List String := paragraph19 ++ paragraph20
abbrev included (spirit demon : Bool) := true
abbrev lapse (p : Person) : Option Nat := if p = «rabbi-shimon-b-lakish» then some 0 else if p = «rebbi-yudan-b-rebbi-ismael» then some 1 else none

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 2).take 3 = ["שִׁמְעוֹן", "בֶּן", "יוֹחָי"]) else
  if p = «rabbi-yannai» then decide ((words.drop 20).take 1 = ["יַנַּיי"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 44).take 1 = ["לָקִישׁ"]) else
  if p = «rebbi-yudan-b-rebbi-ismael» then decide ((words.drop 64).take 4 = ["יוּדָן", "בֵּי", "רִבִּי", "יִשְׁמָעְאֵל"]) else
  false

theorem textualCase (s d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-yudan-b-rebbi-ismael» = true ∧
     (words.drop 14).take 5 = ["כֹּל", "אֲפִילוּ", "רוּחוֹת", "אֲפִילוּ", "שֵׁידִים."]) ∧
    (included s d = true) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

theorem consequence  :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rebbi-yudan-b-rebbi-ismael» = true ∧
     (words.drop 48).take 6 = ["הֲוָה", "נְפִיק", "לֵיהּ", "לְבַר", "מִתְּחוּמָא", "דְּשַׁבָּתָא"] ∧
     (words.drop 71).take 4 = ["הֲוָות", "גוּלְתֵיהּ", "שְׁרָעָה", "מִינֵיהּ"]) ∧
    (lapse «rabbi-shimon-b-lakish» = some 0 ∧ lapse «rebbi-yudan-b-rebbi-ismael» = some 1) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbsorbedInStudy
