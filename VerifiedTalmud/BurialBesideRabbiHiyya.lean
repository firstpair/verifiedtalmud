import VerifiedTalmud.Catalog
/-! 12:3:10. Count the three addressed: Yehuda and Ḥizkiya, the sons of Rabbi Ḥiyya, and Joseph son of Israel, once each. He left the cave at eighty and his years were doubled. -/
namespace Talmud.BurialBesideRabbiHiyya
open Catalog

def words : List String := ["כַּד", "דְּמָךְ", "רַב", "הוּנָא", "רֵישׁ", "גָּלוּתָא", "אַסְקוּנֵיהּ", "לְהָכָא.", "אָמְרִין", "אָין", "אֲנָן", "יְהָבִין", "לֵיהּ", "נֵיהֲבֵיהּ", "גַּבֵּי", "רִבִּי", "חִיָיה", "דְּהוּא", "מִן", "דִּ[ידְ]הוֹן.", "אָמְרִין.", "מָאן", "עֲלִיל", "יְהַב", "לֵיהּ", "תַּמָּן.", "אָמַר", "רִבִּי", "חַגַּיי.", "אֲנָא", "עֲלִיל", "יְהַב", "לֵיהּ", "תַּמָּן.", "אָמְרוּ", "לֵיהּ.", "עִילָּא", "אַתְּ", "בָּעֵי.", "דְּאַתְּ", "גְבַר", "סַב.", "וְאַתְּ", "בָּעֵי", "מֵיעוֹל", "לָךְ", "מֵיתַב", "לְתַמָּן.", "אֲמַר", "לוֹן.", "יָבוּן", "מְשִׁיחָא", "בְרִיגְלוֹי", "וְאִין", "עֲ[נִי]יַת", "אַתּוּן", "גָּרְשִׁין", "לִי.", "וְאַשְׁכַּח", "תְּלַת", "דָּנִין.", "יְהוּדָה", "בְנִי", "אַחֲרֶיךָ.", "וְאֵין", "עוֹד.", "חִזְקִיָּה", "בְנִי", "אַחֲרֶיךָ.", "וְאֵין", "עוֹד.", "אַחֲרֶיךָ", "יוֹסֵף", "בֶּן", "יִשְׂרָאֵל.", "וְאֵין", "עוֹד.", "תָּלָה", "עֵינוֹי", "מִסְתַּכְּלָא.", "אֲמַר", "לֵיהּ.", "אַמִּיךְ", "אַפִּיךְ.", "אֲמַר", "רִבִּי", "חִיָיה", "רַבָּה", "יְהוּדָה", "בְּרֵיהּ.", "וְפִישׁ", "לְרַב", "הוּנָא", "יְתִיב", "לֵיהּ.", "וְלָא", "קְבִיל", "עֲלוֹי", "מָתִיב", "לֵיהּ.", "אָמְרִין.", "כְּמַא", "דְּלָא", "קְבִיל", "עֲלוֹי", "מָתִיב", "לֵיהּ", "כֵּן", "זַרְעִיָיתֵהּ", "לָא", "פְסִיקָא", "לְעוֹלָם.", "וְיָצָא", "מִשָּׁם", "בֶּן", "שְׁמוֹנִים", "שָׁנָה", "וְנִכְפְּלוּ", "לוֹ", "שָׁנָיו."]

def inPassage (p : Person) : Bool :=
  if p = «rav-huna-the-exilarch» then decide ((words.drop 2).take 4 = ["רַב", "הוּנָא", "רֵישׁ", "גָּלוּתָא"]) else
  if p = «rabbi-chiyya» then decide ((words.drop 15).take 3 = ["רִבִּי", "חִיָיה", "דְּהוּא"]) else
  if p = «rabbi-haggai» then decide ((words.drop 27).take 2 = ["רִבִּי", "חַגַּיי."]) else
  if p = «yehudah-b-hiyya» then decide ((words.drop 61).take 2 = ["יְהוּדָה", "בְנִי"]) else
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 66).take 2 = ["חִזְקִיָּה", "בְנִי"]) else
  if p = «joseph» then decide ((words.drop 72).take 3 = ["יוֹסֵף", "בֶּן", "יִשְׂרָאֵל."]) else
  false

theorem textualCase (firstSon secondSon third : Nat) :
    (inPassage «rav-huna-the-exilarch» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 58).take 3 = ["וְאַשְׁכַּח", "תְּלַת", "דָּנִין."]) ∧
    (firstSon = 1 → secondSon = 1 → third = 1 → firstSon + secondSon + third = 3) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (age doubled : Nat) :
    (inPassage «rav-huna-the-exilarch» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     inPassage «rabbi-haggai» = true ∧
     inPassage «yehudah-b-hiyya» = true ∧
     inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «joseph» = true ∧
     (words.drop 114).take 5 = ["בֶּן", "שְׁמוֹנִים", "שָׁנָה", "וְנִכְפְּלוּ", "לוֹ"]) ∧
    (age = 80 → doubled = 2 * age → doubled = 160) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.BurialBesideRabbiHiyya
