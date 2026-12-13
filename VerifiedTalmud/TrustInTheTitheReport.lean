import VerifiedTalmud.Catalog
/-! 1:1:18. In the contrast between Rabbi Yannai’s concern and Rabbi Yoḥanan’s answer in the case of Rabbi Shimon bar Abba, credibility matters precisely when a favorable report supplies otherwise missing evidence. In the absence of independent knowledge, the model removes concern exactly when both the assurance of separation and the trustworthiness of the source are present. -/
namespace Talmud.TrustInTheTitheReport
open Catalog

def words : List String := ["רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּיי", "יִשְׂרָאֵל", "שֶׁאָמַר", "לְבֶן", "לֵוִי", "כּוֹר", "מַעֲשֵׂר", "יֵשׁ", "לָךְ", "בְּיָדִי", "וְהֵילָךְ", "אֶת", "דָּמָיו", "חוֹשֵׁשׁ", "לִתְרוּמַת", "מַעֲשֵׂר", "שֶׁבּוֹ.", "כְּהָדָא", "אֵילוֹפּוּסָה", "יְהַב", "לְרִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא", "מַעֲשֵׂר.", "אָמַר", "לֵיהּ", "מְתוּקָּן", "הוּא.", "אָתָא", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן.", "אָמַר", "לֵיהּ", "אֵילוֹפּוּסָה", "אָחִינוּ", "נֶאֱמָן", "הוּא.", "רִבִּי", "אִיסָּא", "בְּעָא", "קוֹמֵי", "דְרִבִּי", "יוֹחָנָן", "כְּמָה.", "כְּרִבִּי", "יוֹסֵי", "דְּרִבִּי", "יוֹסֵי", "אָמַר", "בַּעַל", "הַבַּיִת", "שֶׁתָּרַם", "אֶת", "הַמַּעְשְׂרוֹת", "מַה", "שֶׁעָשָׂה", "עָשׂוּי.", "אָמַר", "לֵיהּ", "אִין", "בכליה", "קָמַת", "עֲלֵיהּ."]

def concern (knownSeparated trusted report : Bool) := !(knownSeparated || (trusted && report))

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 0).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yannai» then decide ((words.drop 3).take 2 = ["רִבִּי", "יַנַּיי"]) else
  if p = «rabbi-shimon-b-abba» then decide ((words.drop 24).take 4 = ["לְרִבִּי", "שִׁמְעוֹן", "בַּר", "אַבָּא"]) else
  false

theorem textualCase (k r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 17).take 4 = ["חוֹשֵׁשׁ", "לִתְרוּמַת", "מַעֲשֵׂר", "שֶׁבּוֹ."] ∧
     (words.drop 29).take 4 = ["אָמַר", "לֵיהּ", "מְתוּקָּן", "הוּא."] ∧
     (words.drop 39).take 4 = ["אֵילוֹפּוּסָה", "אָחִינוּ", "נֶאֱמָן", "הוּא."]) ∧
    (concern k true r ≠ concern k false r ↔ k = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases k <;> cases r <;> decide

theorem consequence (t r : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     inPassage «rabbi-shimon-b-abba» = true ∧
     (words.drop 31).take 2 = ["מְתוּקָּן", "הוּא."] ∧
     (words.drop 33).take 4 = ["אָתָא", "שָׁאַל", "לְרִבִּי", "יוֹחָנָן."] ∧
     (words.drop 39).take 4 = ["אֵילוֹפּוּסָה", "אָחִינוּ", "נֶאֱמָן", "הוּא."]) ∧
    (concern false t r = false ↔ t = true ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

end Talmud.TrustInTheTitheReport
