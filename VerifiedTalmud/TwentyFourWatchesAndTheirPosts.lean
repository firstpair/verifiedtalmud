import VerifiedTalmud.Catalog
/-! 4:2:1–2. The post of each watch had priests, Levites and Israelites. Priests and Levites go up, while the Israelites of the watch gather in their towns and read the account of creation. -/
namespace Talmud.TwentyFourWatchesAndTheirPosts
open Catalog

def paragraph1 : List String := ["משנה:", "אֵילּוּ", "הֵן", "הַמַּעֲמָדוֹת", "צַו", "אֶת", "בְּנֵי", "יִשְׂרָאֵל", "אֶת", "קָרְבָּנִי", "לַחְמִי", "לְאִשַּׁי.", "וְכִי", "הֵיאַךְ", "קָרְבָּנוֹ", "שֶׁל", "אָדָם", "קָרֵב", "וְהוּא", "אֵינוֹ", "עוֹמֵד", "עַל", "גַּבָּיו", "אֶלָּא", "שֶׁהִתְקִינוּ", "הַנְּבִיאִים", "הָרִאשׁוֹנִים", "עֶשְׂרִים", "וְאַרְבַּע", "מִשְׁמָרוֹת.", "וְעַל", "כָּל", "מִשְׁמָר", "וּמִשְׁמָר", "הָיָה", "מַעֲמָד", "בִּירוּשָׁלַיִם", "שֶל", "כֹּהֲנִים", "וְשֶׁל", "לְוִיִּם", "וְשֶׁל", "יִשְׂרְאֵל.", "הִגִּיעַ", "זְמַן", "הַמִּשְׁמָר", "כֹּהֲנָיו", "וּלְוִיָיו", "עוֹלִין", "לִירוּשָׁלִַם", "וְיִשְׂרָאֵל", "שֶׁבְּאוֹתוֹ", "הַמִּשְׁמָר", "מִתְכַּנְּסִין", "בְּעָרֵיהֶן", "וְקוֹרְאִין", "בְּמַעֲשֵׂה", "בְרֵאשִׁית:"]
def paragraph2 : List String := ["הלכה:", "לָא", "צוֹרְכָא", "דִי", "לָא", "אֵילּוּ", "הֵן", "הַמַּעֲמָדוֹת", "מִתְכַּנְּסִין", "בְּעָרֵיהֶן", "וְקוֹרִין", "בְּמַעֲשֵׂה", "בְרֵאשִׁית.", "בָּא", "לְהַתְחִיל", "מִתְּחִילַּת", "הַפָּרָשָׁה."]

def words : List String := paragraph1 ++ paragraph2
abbrev watches : Nat := 24
abbrev groups : List String := ["כהנים", "לוים", "ישראל"]
abbrev goesUp (priestOrLevite inWatch : Bool) := priestOrLevite && inWatch

theorem textualCase  :
    ((words.drop 27).take 3 = ["עֶשְׂרִים", "וְאַרְבַּע", "מִשְׁמָרוֹת."] ∧
     (words.drop 37).take 6 = ["שֶל", "כֹּהֲנִים", "וְשֶׁל", "לְוִיִּם", "וְשֶׁל", "יִשְׂרְאֵל."]) ∧
    (watches = 24 ∧ groups.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (p : Bool) :
    ((words.drop 66).take 5 = ["מִתְכַּנְּסִין", "בְּעָרֵיהֶן", "וְקוֹרִין", "בְּמַעֲשֵׂה", "בְרֵאשִׁית."]) ∧
    (goesUp p true = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

end Talmud.TwentyFourWatchesAndTheirPosts
