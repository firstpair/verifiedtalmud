import VerifiedTalmud.Catalog
/-! 4:3:3–4. The first flag marks a large animal, the second a place whose custom forbids selling. Small animals may be sold where no custom forbids it. Rebbi Immi the Babylonian, who speaks in the next paragraph, is left unnamed because the catalog has no entry for him. A large animal could make its Jewish owner liable for a purification offering if it worked on the Sabbath, as when it is sold on trial and returned; so no custom permits it. -/
namespace Talmud.LargeAnimalsNeverSoldToGentiles
open Catalog

def paragraph3 : List String := ["מְקוֹם", "שֶׁנָּהֲגוּ", "שֶׁלֹּא", "לִמְכּוֹר", "אֵין", "מוֹכְרִין.", "לָמָּה.", "שֶׁהוּא", "מוֹצִיאָהּ", "מִידֵי", "גִיזָה.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיְתָה", "עֵז.", "שֶׁהוּא", "מוֹצִיאָהּ", "מִידֵי", "בְכוֹרָה.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיָה", "זָכָר.", "שֶׁהוּא", "מוֹצִיאוֹ", "מִידֵי", "מַתָּנוֹת.", "מֵעַתָּה", "חִיטִּין", "אַל", "יִמְכּוֹר", "לֹו.", "שֶׁהוּא", "מוֹצִיאָן", "מִידֵי", "חַלָּה.", "יַיִן", "וְשֶׁמֶן", "אַל", "יִמְכּוֹר", "לוֹ.", "שֶׁהוּא", "מוֹצִיאָן", "מִידֵי", "בְרָכָה."]
def paragraph4 : List String := ["בְּכָל", "מָקוֹם", "אֵין", "מוֹכְרִין", "לָהֶן", "בְּהֵמָה", "גַסָּה.", "מַה", "בֵין", "גַּסָּה", "מַה", "בֵין", "בְּהֵמָה", "דַקָּה.", "בְּהֵמָה", "גָסָּה", "יֵשׁ", "בָּהּ", "חִיּוּב", "חַטָּאת.", "בְּהֵמָה", "דַקָּה", "אֵין", "בָּהּ", "חִיּוּב", "חַטָּאת.", "וְאֵינוֹ", "חוֹלֵב", "וְאֵינוּ", "גוֹזֵז.", "תַּמָּן", "הוּא", "מִתְחַיֵיב.", "בְּרַם", "הָכָא", "הִיא", "מִתְחַיֶיבֶת.", "וְכֵיוָן", "שֶׁהוּא", "מוֹכְרָהּ", "לוֹ", "לֹא", "בְהֶמְתּוֹ", "שֶׁלְּגוֹי", "הִיא.", "אָמַר", "רִבִּי", "אִימִּי", "בַּבְלָיָיא", "בְשֵׁם", "רַבָּנִין", "דְּתַמָּן.", "פְּעָמִים", "שֶׁהוּא", "מוֹכְרָהּ", "לוֹ", "לְנִיסָּיוֹן.", "וְהוּא", "מַחֲזִירָהּ", "לוֹ", "לְאַחַר", "ג׳", "יָמִים.", "וְנִמְצָא", "עוֹבֵר", "עֲבֵירָה", "בִבְהֶמְתּוֹ", "שֶׁלְּיִשְׂרָאֵל.", "מֵעַתָּה", "לְנִיסָּיוֹן", "אָסוּר.", "שֶׁלֹּא", "לְנִיסָּיוֹן", "מוּתָּר.", "זוֹ", "מִפְּנֵי", "זוֹ."]

def words : List String := paragraph3 ++ paragraph4
abbrev maySell (large customForbids : Bool) : Bool := !large && !customForbids

theorem textualCase  :
    ((words.drop 0).take 5 = ["מְקוֹם", "שֶׁנָּהֲגוּ", "שֶׁלֹּא", "לִמְכּוֹר", "אֵין"]) ∧
    (maySell false true = false ∧ maySell false false = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    ((words.drop 45).take 7 = ["בְּכָל", "מָקוֹם", "אֵין", "מוֹכְרִין", "לָהֶן", "בְּהֵמָה", "גַסָּה."]) ∧
    (maySell true c = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.LargeAnimalsNeverSoldToGentiles
