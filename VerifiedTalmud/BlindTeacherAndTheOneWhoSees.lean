import VerifiedTalmud.Catalog
/-! 8:8:13. He contrasts himself, seen but not seeing, with the One who sees and is not seen; the first flag marks seeing, the second being seen. A great sage sat below him, and the townspeople inferred greatness from that alone; the first flag marks the sage’s seat. Rabbi Eliezer ben Jacob has two catalog entries and is not named. -/
namespace Talmud.BlindTeacherAndTheOneWhoSees
open Catalog

def words : List String := ["רִבִּי", "הוֹשַׁעְיָא", "רַבָּה", "הֲוָה", "רַבֵּיהּ", "דִּבְרֵיהּ", "חַד", "דְּסַגְיָא", "נְהוֹרָיָא", "וַהֲוָה", "יְלִיף", "אֲכַל", "עִימֵּיהּ", "בְּכָל", "יוֹם.", "חַד", "זְמָן", "הֲוָה", "אָרְחִין", "וְלָא", "מְטָא", "מֵיכוּל", "עִימֵּיהּ.", "בְּרוּמְשָׁא", "סְלִיק", "לְגַבֵּיהּ", "אָמַר", "לֵיהּ", "לֹא", "יִכְעוֹס", "מָרִי", "עָלָי", "בְּגִין", "דַּהֲוָה", "לִי", "אָרְחִין", "וְלַא", "בְּעִית", "מִיבְזֵיָּא", "אִיקָּרֵיהּ", "דְּמָרִי.", "בְּגִין", "כֵּן", "דְּלָא", "אָכְלִית", "עִמָךְ", "יוֹמָא", "דֵין.", "אָמַר", "לֵיהּ", "אַתָּה", "פִּיַיסְתָּ", "לְמָאן", "דְּמִיתְחָמִי", "וְלָא", "חָמִי", "דֵּין", "דְּחָמִי", "וְלַא", "מִיתְחָמִי", "יְקַבֵּל", "פִּייוּסָךְ.", "אָמַר", "לֵיהּ", "הָדָא", "מְנָא", "לָךְ", "אָמַר", "לֵיהּ", "מֵרִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב.", "דְּרִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "עַל", "חַד", "דְּסַגְיָא", "נְהוֹרָא", "לְקַרְתֵּיהּ", "יְתַב", "לֵיהּ", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "לְרַע", "מִינֵיהּ", "דִּי", "אָמְרִין", "דְּאִילּוּלֵא", "דְּהוּא", "בַּר", "נַשָּׁא", "רַבָּא", "לָא", "יְתַב", "לֵיהּ", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "לְרַע", "מִינֵיהּ.", "עָבְדּוּן", "לֵיהּ", "פַּרְנָסָה", "דְּאִיקָר.", "אָמַר", "לָהוּ", "מַהוּ", "הָכֵין.", "אָמְרוּ", "לֵיהּ", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "יְתִיב", "לְרַע", "מִינָּךְ.", "וּצְלִי", "עֲלוֹי", "הָדָא", "צְלוּתָא", "אַתָּה", "גָמַלְתָּ", "חֶסֶד", "לְמָאן", "דְּמִיתְחָמִי", "וְלָא", "חָמִי.", "דֵּין", "דְּחָמִי", "וְלַא", "מִתְחָמִי", "יְקַבֵּל", "פִּיוּסָךְ", "וְיִגְמוֹל", "יָתָךְ", "חֶסֶד."]

abbrev seesUnseen (sees seen : Bool) := sees && !seen
abbrev honored (sageBelow great : Bool) := sageBelow || great

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 1).take 2 = ["הוֹשַׁעְיָא", "רַבָּה"]) else
  false

theorem textualCase (s : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 50).take 6 = ["אַתָּה", "פִּיַיסְתָּ", "לְמָאן", "דְּמִיתְחָמִי", "וְלָא", "חָמִי"]) ∧
    (seesUnseen true s = !s) := by
  refine ⟨by decide, ?_⟩
  cases s <;> decide

theorem consequence (g : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 92).take 5 = ["דְּאִילּוּלֵא", "דְּהוּא", "בַּר", "נַשָּׁא", "רַבָּא"]) ∧
    (honored true g = true) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.BlindTeacherAndTheOneWhoSees
