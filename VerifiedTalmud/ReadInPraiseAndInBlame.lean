import VerifiedTalmud.Catalog
/-! 1:1:6. Three pairs are given: willing hearts and the golden earrings, leading out and gathering against Moses, singing and raising the voice. The first flag marks acting early, the second corruption. Every corruption they did, they did eagerly, early in the morning. -/
namespace Talmud.ReadInPraiseAndInBlame
open Catalog

def words : List String := ["רִבִּי", "יְהוּדָה", "בַּר", "פָּזִי", "בְשֵׁם", "רִבִּי.", "הֵן", "נִקְרָא", "וְלֹא", "נִבְהַת.", "לְטוֹבָה", "כֹּל", "נְדִיב", "לֵב.", "לְרָעָה", "וַיִּתְפָּרְקוּ", "כָּל", "הָעָם", "אֶת", "נִזְמֵי", "הַזָּהָב", "אֲשֶׁר", "בְּאָזְנֵיהֶם.", "לטוֹבָה", "וַיּוֹצֵא", "מֹשֶׁה", "אֶת", "הָעָם.", "לְרָעָה", "וַתִּקְרְבוּן", "אֵלַי", "כּוּלְּכֶם.", "לְטוֹבָה", "אָז", "יָשִׁיר", "מֹשֶׁה", "וּבְנֵי", "יִשְׂרָאֵל.", "לְרָעָה", "וַיִּשָּׂא", "כָּל", "הָעֵדָה", "וַיִּתְּנוּ", "אֶת", "קוֹלָם.", "אָמַר", "רִבִּי", "חִיָיא", "בַּר", "בָּא.", "אָכֵן", "הִשְׁכִּימוּ", "הִשְׁחִיתוּ.", "כָּל", "הַשְׁחָתָה", "שֶׁהָיוּ", "עוֹשִׂין", "בְּהַשְׁכָּמָה", "הָיוּ", "עוֹשִׂין", "אוֹתָהּ.", "אָמַר", "רִבִּי", "בָּא", "בַּר", "אָחָא.", "אֵין", "אַתְּ", "יָכוֹל", "לַעֲמוֹד", "עַל", "אוֹפִי", "שֶׁלְּאוּמָּה", "הַזֹּאת.", "נִתְבָּעִין", "לָעֶגֶל", "וְנוֹתְנִין.", "נִתְבָּעִין", "לַמִּשְׁכָּן", "וְנוֹתְנִין.", "תַּנָּה", "רִבִּי", "יוֹסֵה", "בֶּן", "חֲנִינָה", "הָדָא", "מַתְנִיתָא.", "וְעָשִׂיתָ", "כַפּוֹרֶת", "זָהָב", "טָהוֹר.", "יָבוֹא", "זָהָב", "שֶׁלְכַּפֹּרֶת", "וִיכַפֵּר", "עַל", "זְהָבוֹ", "שֶׁלְעֶגֶל."]

abbrev verses (pairs : Nat) : Nat := 2 * pairs
abbrev zealous (early corrupt : Bool) : Bool := early && corrupt

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 0).take 4 = ["רִבִּי", "יְהוּדָה", "בַּר", "פָּזִי"]) else
  if p = «rabi» then decide ((words.drop 3).take 3 = ["פָּזִי", "בְשֵׁם", "רִבִּי."]) else
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 46).take 4 = ["רִבִּי", "חִיָיא", "בַּר", "בָּא."]) else
  false

theorem textualCase (p : Nat) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 6).take 4 = ["הֵן", "נִקְרָא", "וְלֹא", "נִבְהַת."]) ∧
    (p = 3 → verses p = 6) := by
  refine ⟨by decide, ?_⟩
  unfold verses
  omega

theorem consequence (e c : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-chiyya-b-abba» = true ∧
     (words.drop 50).take 3 = ["אָכֵן", "הִשְׁכִּימוּ", "הִשְׁחִיתוּ."]) ∧
    (zealous true c = c ∧ (zealous e c = true → e = true)) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases c <;> decide

end Talmud.ReadInPraiseAndInBlame
