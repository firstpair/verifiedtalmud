import VerifiedTalmud.Catalog
/-! 2:1:7. Consider exactly the two cases listed. The text does not allocate the positions between Rabbi Abbahu and the sages. Compare the two stated grounds for loss of dignity and public exposure without equating their consequences. In a public case the second ground still requires both parties. -/
namespace Talmud.AbahuVeilAlternatives
open Catalog

def words : List String := ["כָּתוּב", "אֶחָד", "אוֹמֵר", "אֶל", "פְּנֵי", "הַכַּפֹּרֶת", "וְכָתוּב", "אַחֵר", "אוֹמֵר", "אֶל", "פְּנֵי", "פָּרוֹכֶת", "הַקּוֹדֶשׁ.", "רִבִּי", "אָחָא", "אָמַר.", "אִיתפַּלְּגוֹן", "רִבִּי", "אַבָּהוּ", "וְרַבָּנִן.", "חַד", "אָמַר.", "חָטָא", "הַנָּשִׂיא", "הַגְּדוּלָּה", "בִמְקוֹמָהּ.", "חָטָא", "הַצִּיבּוּר", "אֵין", "הַגְּדוּלָּה", "בִמְקוֹמָהּ.", "וְחוֹרָנָה", "אָמַר.", "לְפִי", "שֶׁחָטְאוּ", "הַלָּמֵד", "וְהַמְּלַמֵּד.", "לְפִיכָךְ", "יֵצְאוּ", "לַחוּץ", "וְיִתְפַּרְסְמוּ.", "עַל", "שֵׁם", "וְהוֹצִיא", "אֶת", "הַפָּר", "אֶל", "מִחוּץ", "לַמַּחֲנֶה.", "תַּנֵּי", "חִזְקִיָּה.", "רֶמֶז.", "כָּל", "מָקוֹם", "שֶׁיֵּשׁ", "מָשִׁיחַ", "יֵשׁ", "אָרוֹן.", "וְכָל", "מָקוֹם", "שֶׁאֵין", "מָשִׁיחַ", "אֵין", "אָרוֹן.", "וְאַתְיָיא", "כַיי", "דָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "יַנַּא", "בְשֵׁם", "רִבִּי", "אָחָא.", "חֲמִשָּׁה", "דְבָרִים", "הָיָה", "הַמִּקְדָּשׁ", "הָאַחֲרוֹן", "חָסֵר", "מִן", "הָרִאשׁוֹן.", "וְאֵילּוּ", "הֵן.", "אֵשׁ", "וְאָרוֹן", "וְאוּרִים", "וְתוּמִּים", "וְשֶׁמֶן", "הַמִּשְׁחָה", "וְרוחַ", "הַקּוֹדֶשׁ.", "עַל", "שֵׁם", "וְאֶרְצֶה", "בּוֹ", "וְאֶכָּבְדָה.", "וְאֶכָּבְדָ", "כָתוּב", "חָסֵר", "ה״א.", "אֵילּוּ", "חֲמִשָּׁה", "דְבָרִים", "שֶׁהָיָה", "הַמִּקְדָּשׁ", "הָאַחֲרוֹן", "חָסֵר", "מִן", "הָרִאשׁוֹן."]

abbrev dignityLost (publicSin : Bool) := publicSin
abbrev publicExposure (learner teacher : Bool) := learner && teacher

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 18).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 16).take 4 = ["אִיתפַּלְּגוֹן", "רִבִּי", "אַבָּהוּ", "וְרַבָּנִן."] ∧
     (words.drop 22).take 9 = ["חָטָא", "הַנָּשִׂיא", "הַגְּדוּלָּה", "בִמְקוֹמָהּ.", "חָטָא", "הַצִּיבּוּר", "אֵין", "הַגְּדוּלָּה", "בִמְקוֹמָהּ."]) ∧
    (dignityLost a ≠ dignityLost b ↔ a ≠ b) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (l t : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 33).take 8 = ["לְפִי", "שֶׁחָטְאוּ", "הַלָּמֵד", "וְהַמְּלַמֵּד.", "לְפִיכָךְ", "יֵצְאוּ", "לַחוּץ", "וְיִתְפַּרְסְמוּ."]) ∧
    (dignityLost true ≠ publicExposure l t ↔ l = false ∨ t = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases t <;> decide

end Talmud.AbahuVeilAlternatives
