import VerifiedTalmud.Catalog
/-! 5:4:8. The first flag is the apology made to the one who is seen but does not see; the second is the One Who sees and is not seen, who receives it. Rebbi Eliezer ben Jacob sat below a blind visitor, so the town honored him. The first flag is the sage sitting below; which of the two catalog namesakes he is is not settled, so he is not named here. -/
namespace Talmud.SeenAndNotSeeing
open Catalog

def words : List String := ["רִבִּי", "הוֹשַׁעְיָה", "רַבָּה", "הֲוָה", "רַבֵּיהּ", "דִּבְרֵיהּ", "חַד", "דְּסַגִּי", "נְהוּרָא", "וַהֲוָה", "יְלִיף", "אֲכִיל", "עִימֵּיהּ", "בְּכָל", "יוֹם.", "חַד", "זְמַן", "הֲוָה", "לֵיהּ", "אוֹרְחִין", "וְלָא", "מְטָא", "מֵיכוֹל", "עִימֵּיהּ.", "בְּרוּמְשָׁא", "סְלִיק", "לְגַבֵּיהּ.", "אָמַר", "לֵיהּ.", "לֹא", "יִכְעוֹס", "מָרִי", "עָלַיי.", "בְּגִין", "דַּהֲוָה", "לִי", "אוֹרְחִין", "יוֹמָא", "דֵין.", "[דְּאָמְרִית", "דְּלָא", "לִיבְזוּי", "בִּיקָרָא", "דְמָרִי", "יוֹמָא", "דֵין", "בְּגִין", "לֹא", "אָכְלִית", "עִם", "מָרִי", "יוֹמָא", "דֵין.]", "אַמַר", "לֵיהּ.", "אַתָּה", "פִּיַיסְתָּה", "לְמָאן", "דְּמִיתְחֲמֵי", "וְלָא", "חֲמִי.", "דֵּין", "דַּחֲמִי", "וְלָא", "מִיתְחֲמֵי", "יְקַבֵּל", "פִּיּוּסָךְ.", "אַמַר", "לֵיהּ.", "הָדָא", "מְנָא", "לָךְ.", "אַמַר", "לֵיהּ.", "מֵרִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב.", "[דְּ]רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "עָאַל", "חַד", "דְּסַגִּי", "נְהוּרָה", "לְקַרְתֵּיהּ.", "יְתַב", "לֵיהּ", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "לְרַע", "מִינֵּיהּ.", "דְּיֵימְרוּן", "דְּאִילוּלֵי", "דְּהוּא", "בַּר", "נַשָּׁא", "רַבָּא", "לָא", "יְתַב", "לֵיהּ", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "לְרַע", "מִינֵּיהּ.", "עַבְדּוּן", "לֵיהּ", "פַּרְנָסָה", "דְאִיקָר.", "אֲמַר", "לוֹן.", "מָהוּ", "הָכֵין.", "אָמְרוֹן", "לֵיהּ.", "רִבִּי", "אֱלִיעֶזֶר", "בֶּן", "יַעֲקֹב", "יְתִיב", "לְרַע", "מִינָּךְ.", "וּצְלוֹי", "עֲלוֹי", "הָדָא", "צְלוּתָא.", "אַתָּה", "גָמַלְתָּה", "חֶסֶד", "לְמָאן", "דְּמִיתְחֲמֵי", "וְלָא", "חֲמִי.", "דֵּין", "דַּחֲמִי", "וְלָא", "מִיתְחֲמֵי", "יִגְמוֹל", "יָתָךְ", "חֶסֶד."]

abbrev requited (appeased : Bool) (seesUnseen : Bool) := appeased && seesUnseen
abbrev providedInHonor (sageSatBelow townThinksHimGreat : Bool) := sageSatBelow && townThinksHimGreat

def inPassage (p : Person) : Bool :=
  if p = «rabbi-oshaya» then decide ((words.drop 0).take 3 = ["רִבִּי", "הוֹשַׁעְיָה", "רַבָּה"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 55).take 6 = ["אַתָּה", "פִּיַיסְתָּה", "לְמָאן", "דְּמִיתְחֲמֵי", "וְלָא", "חֲמִי."]) ∧
    (requited true true = true ∧ requited false true = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-oshaya» = true ∧
     (words.drop 87).take 8 = ["יְתַב", "לֵיהּ", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "לְרַע", "מִינֵּיהּ."]) ∧
    (providedInHonor true t = t ∧ providedInHonor false t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.SeenAndNotSeeing
