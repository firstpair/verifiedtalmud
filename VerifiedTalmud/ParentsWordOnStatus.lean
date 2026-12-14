import VerifiedTalmud.Catalog
/-! 4:7:1–2. A true flag selects Rabbi Yehuda’s view in the Mishnah. Rabbi Abbahu in the name of Rabbi Yoḥanan: he is believed to give to him but not to take from him. -/
namespace Talmud.ParentsWordOnStatus
open Catalog

def paragraph1 : List String := ["משנה:", "הָאוֹמֵר", "בְּנִי", "זֶה", "מַמְזֵר", "אֵינוֹ", "נֶאֱמָן.", "וַאֲפִילוּ", "שְׁנֵיהֶן", "אוֹמְרִין", "עַל", "הָעוֹבֵר", "שֶׁבְּמֵיעֵיהָ", "מַמְזֵר", "הוּא", "אֵינָן", "נֶאֱמָנִין.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "נֶאֱמָנִין."]
def paragraph2 : List String := ["הלכה:", "הָאוֹמֵר", "בְּנִי", "זֶה", "מַמְזֵר", "אֵינוֹ", "נֶאֱמָן", "כול׳.", "תַּמָּן", "תַּנִּינָן.", "הָאוֹמֵר.", "בְּנִי", "זֶה.", "נֶאֱמָן.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לָתֵת", "לוֹ", "אֲבָל", "לֹא", "לִיקַּח", "מִמֶּנּוּ.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְלָא", "מַתְנִיתָא", "הִיא.", "אֲפִילוּ", "שְׁנֵיהֶן", "אוֹמְרִין", "עַל", "הָעוֹבֵר", "שֶׁבְּמֵעֵיהָ", "מַמְזֵר", "הוּא", "אֵינָן", "נֶאֱמָנִין.", "דִּילְמָא", "עַל", "דְּרִבִּי", "יְהוּדָה", "אִיתְאֲמָרַת.", "דְּרִבִּי", "יוּדָה", "אוֹמֵר.", "נֶאֱמָנִין", "עָלֶיהָ.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "לָתֵת", "לוֹ", "אֲבָל", "לֹא", "לִיקַּח", "מִמֶּנּוּ.", "אָמַר", "רִבִּי", "חִזְקִיָּה.", "עוֹד", "הִיא", "מַתְנִיתָא.", "כִּי", "אֶת", "הַבְּכוֹר", "בֶּן", "הַשְּׂנוּאָה", "יַכִּיר.", "הָיוּ", "מַחֲזִיקִים", "בּוֹ", "שֶׁהוּא", "בְנוֹ", "וּבִשְׁעַת", "מִיתָתוֹ", "אָמַר.", "אֵינוֹ", "בְנוֹ.", "אֵינוֹ", "נֶאֱמָן.", "שֶׁאֵינוֹ", "בְנוֹ", "וּבִשְׁעַת", "מִיתָתוֹ", "אָמַר.", "בְּנִי", "הוּא.", "נֶאֱמָן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "עַל", "קַדְמִיָיתָא", "נֶאֱמָן.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "זְרִיקָן", "בְּשֵׁם", "רִבִּי", "הוּנָא.", "הָיוּ", "מַחֲזִיקִין", "אוֹתוֹ", "שֶׁהוּא", "מִשִּׁפְחָתוֹ", "נֶאֱמָן.", "הָיָה", "עוֹמֵד", "בְּצַד", "הַמּוּכְסִין", "וְאָמַר.", "בְּנִי", "הוּא.", "וְחָזַר", "וְאָמַר", "עַבְדִּי", "הוּא.", "נֶאֱמָן.", "עַבְדִּי", "הוּא.", "וְחָזַר", "וְאָמַר", "בְּנִי", "הוּא.", "אֵינוֹ", "נֶאֱמָן.", "אִית", "תַּנָּיֵי", "תַנֵּי.", "נֶאֱמָן.", "אָמַר", "רִבִּי", "מָנָא.", "בְּגִין", "אִילֵּין", "כּוּתָאֵי", "דִּינּוּן", "מְשַׁעְבְּדִין", "בִּבְנֵיהֶן."]

def words : List String := paragraph1 ++ paragraph2
abbrev believedAboutMamzer (likeYehuda : Bool) := likeYehuda
abbrev believedAsSon (toGive toTake : Bool) := toGive && !toTake

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 17).take 4 = ["רִבִּי", "יְהוּדָה", "אוֹמֵר", "נֶאֱמָנִין."]) else
  if p = «rabbi-abahu» then decide ((words.drop 35).take 3 = ["רִבִּי", "אַבָּהוּ", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 37).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (y : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 15).take 6 = ["אֵינָן", "נֶאֱמָנִין.", "רִבִּי", "יְהוּדָה", "אוֹמֵר", "נֶאֱמָנִין."]) ∧
    (believedAboutMamzer y = true ↔ y = true) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

theorem consequence (t : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 40).take 6 = ["לָתֵת", "לוֹ", "אֲבָל", "לֹא", "לִיקַּח", "מִמֶּנּוּ."]) ∧
    (believedAsSon true t = true ↔ t = false) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

end Talmud.ParentsWordOnStatus
