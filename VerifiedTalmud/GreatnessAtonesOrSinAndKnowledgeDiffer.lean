import VerifiedTalmud.Catalog
/-! 3:2:2. The flags mark Rebbi Yose’s reason (rather than the colleagues’ “greatness atones”) and a sin whose offering differs between his status at the sin and at his knowledge. Both reasons exempt him when the offerings differ. Rebbi Simeon is the Mishnah’s Rabbi Shimon (bar Yoḥai); Rebbi Yose is taken to be Rabbi Yose b. Zevida by the project’s convention. With the same flags: for sins such as hearing an adjuration, a rash oath or impurity of the Sanctuary the offering is the same for all, so for Rebbi Yose he is liable, while for the colleagues greatness still atones. -/
namespace Talmud.GreatnessAtonesOrSinAndKnowledgeDiffer
open Catalog

def words : List String := ["הלכה:", "חָטְאוּ", "עַד", "שֶׁלֹּא", "נִתְמַנּוּ", "כול׳.", "חֲבֵרַיָיא", "אָמְרִין", "טַעֲמָא", "דְרִבִּי", "שִׁמְעוֹן.", "מִשֵּׁם", "שֶׁהַגְּדוּלָּה", "מְכַפֶּרֶת.", "אָמַר", "רִבִּי", "יוּסֵי.", "שֶׁאֵין", "חֵטְאוֹ", "וִידִיעָתוֹ", "שָׁוִין.", "מַה", "מַפְקָה", "מִבֵּינֵיהוֹן.", "רֵישָׁא", "דְפִירְקָא.", "כֹּהֵן", "מָשִׁיחַ", "שֶׁחָטָא", "וְאַחַר", "כָּךְ", "עָבַר", "מִמְּשִׁיחוּתוֹ.", "וְכֵן", "נָשִׂיא", "שֶׁחָטָא", "וְאַחַר", "כָּךְ", "עָבַר", "מִגְּדוּלָּתוֹ.", "כֹּהֵן", "מָשִׁיחַ", "מֵבִיא", "פָר", "וְהַנָּשִׂיא", "מֵבִיא", "שָׂעִיר.", "חָטְאוּ", "בְסָפֵק.", "מָאן", "דָּמַר.", "מִשֵּׁם", "שֶׁהַגְּדוּלָּה", "מְכַפֶּרֶת.", "כְּשֵׁם", "שֶׁהִיא", "מְכַפֶּרֶת", "עַל", "הַוַּדַּאי", "כָּךְ", "הִיא", "מְכַפֶּרֶת", "עַל", "הַסָּפֵק.", "מָאן", "דָּמַר.", "אֵין", "חֵטְאוֹ", "וִידִיעָתוֹ", "שָׁוִין.", "אֵין", "חֵטְאוֹ", "וִידִיעָתוֹ", "שָׁוִין.", "חָטְאוּ", "עַד", "שֶׁלֹּא", "נִתְמַנּוּ", "מִשֶׁנִּתְמַנּוּ", "עָבְרוּ.", "מָאן", "דָּמַר.", "מִשֵּׁם", "שֶׁהַגְּדוּלָּה", "מְכַפֶּרֶת.", "כִּיפְּרָה", "גְּדוּלָּה", "עַל", "הָרִאשׁוֹן", "וְחַיָיב", "עַל", "הַשֵּׁינִי", "וְעַל", "הַשְּׁלִישִׁי.", "מָאן", "דָּמַר.", "אֵין", "חֵטְאוֹ", "וִידִיעָתוֹ", "שָׁוִין.", "חָטְאוּ", "עַל", "שְׁמִיעַת", "קוֹל", "וְעַל", "בִּיטּוּי", "שְׂפָתַיִם", "וְעַל", "טוּמְאַת", "מִקְדָּשׁ", "וְקֳדָשָׁיו.", "מָאן", "דָּמַר.", "אֵין", "חֵטְאוֹ", "וִידִיעָתוֹ", "שָׁוִין.", "הֲרֵי", "חֵטְאוֹ", "וִידִיעָתוֹ", "שָׁוִין.", "מָאן", "דָּמַר.", "מִשֵּׁם", "שֶׁהַגְּדוּלָּה", "מְכַפֶּרֶת.", "אֲפִילוּ", "כֵן", "הַגְּדוּלָּה", "מְכַפֶּרֶת."]

abbrev exemptAfterAppointment (yoseView offeringDiffers : Bool) := !yoseView || offeringDiffers

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 9).take 2 = ["דְרִבִּי", "שִׁמְעוֹן."]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 15).take 2 = ["רִבִּי", "יוּסֵי."]) else
  false

theorem textualCase (d : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 14).take 6 = ["אָמַר", "רִבִּי", "יוּסֵי.", "שֶׁאֵין", "חֵטְאוֹ", "וִידִיעָתוֹ"]) ∧
    (exemptAfterAppointment true true = true ∧ exemptAfterAppointment false d = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> decide

theorem consequence (v : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 117).take 3 = ["הֲרֵי", "חֵטְאוֹ", "וִידִיעָתוֹ"]) ∧
    (exemptAfterAppointment true false = false ∧ exemptAfterAppointment v true = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.GreatnessAtonesOrSinAndKnowledgeDiffer
