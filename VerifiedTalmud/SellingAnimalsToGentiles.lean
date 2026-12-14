import VerifiedTalmud.Catalog
/-! 1:6:3–4. It depends on local custom. The passage tests reasons for the custom and rejects them. The reason reported from the rabbis of Babylonia is a sale on trial: if the animal is returned after three days, a Jew’s animal turns out to have worked on Shabbat. Rabbi Ami the Babylonian, who reports it, is not linked. -/
namespace Talmud.SellingAnimalsToGentiles
open Catalog

def paragraph3 : List String := ["מְקוֹם", "שֶׁנָּהֲגוּ", "שֶׁלֹּא", "לִמְכּוֹר", "אֵין", "מוֹכְרִין.", "לָמָּה.", "מִפְּנֵי", "שֶׁמּוֹצִיאָהּ", "מִידֵי", "גִיזָה.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיְתָה", "עֵז.", "מִפְּנֵי", "שֶׁמּוֹצִיאָהּ", "מִידֵי", "בְכוֹרָה.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיָה", "זָכָר.", "מִפְּנֵי", "שֶׁמּוֹצִיאוֹ", "מִידֵי", "מַתָּנוֹת.", "מֵעַתָּה", "חִיטִּין", "אַל", "יִמְכּוֹר", "לוֹ", "מִפְּנֵי", "שֶׁמּוֹצִיאוֹ", "מִן", "הַחַלָּה.", "יַיִן", "וְשֶׁמֶן", "אַל", "יִמְכּוֹר", "לוֹ", "מִפְּנֵי", "שֶׁמּוֹצִיאָן", "מִן", "הַבְּרָכָה."]
def paragraph4 : List String := ["בְּכָל", "מָקוֹם", "אֵין", "מוֹכְרִין", "לָהֶם", "בְּהֵמָה", "גַסָּה.", "לָמָּה.", "בְּהֵמָה", "גָסָּה", "יֵשׁ", "בָּהּ", "חִיּוּב", "חַטָּאת", "וּבְהֵמָה", "דַקָּה", "אֵין", "בָּהּ", "חִיּוּב", "חַטָּאת.", "וְאֵינוֹ", "חוֹלֵב", "וְאֵינוּ", "גוֹזֵז.", "אָמַר.", "תַּמָּן", "הִיא", "מִתְחַיֶיבֶת.", "בְּרַם", "הָכָא", "הוּא", "מִתְחַיֵיב.", "מִכֵּיוָן", "שֶׁהוּא", "מוֹכְרָהּ", "לוֹ", "לֹא", "כִבְהֶמְתּוֹ", "שֶׁלְּגוֹי", "הִיא.", "רִבִּי", "אִמִּי", "בַּבְלָיָיא", "בְשֵׁם", "רַבָּנִין", "דְּתַמָּן.", "פְּעָמִים", "שֶׁמּוֹכְרָהּ", "לוֹ", "לְנִיסָּיוֹן", "וְהוּא", "מַחֲזִירָהּ", "לְאַחַר", "ג׳", "יָמִים", "וְנִמְצָא", "עוֹבֵד", "עֲבוֹדָה", "בִבְהֶמְתּוֹ", "שֶׁלְּיִשְׂרָאֵל.", "מֵעַתָּה", "לְנִיסָּיוֹן", "אָסוּר", "שֶׁלֹּא", "לְנִיסָּיוֹן", "מוּתָּר.", "זוֹ", "מִפְּנֵי", "זוֹ."]

def words : List String := paragraph3 ++ paragraph4
abbrev saleForbidden (largeAnimal customForbids : Bool) := largeAnimal || customForbids
abbrev jewsAnimalWorked (soldOnTrial returned : Bool) := soldOnTrial && returned

theorem textualCase (c : Bool) :
    ((words.drop 0).take 6 = ["מְקוֹם", "שֶׁנָּהֲגוּ", "שֶׁלֹּא", "לִמְכּוֹר", "אֵין", "מוֹכְרִין."]) ∧
    (saleForbidden false c = true ↔ c = true) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

theorem consequence (c t : Bool) :
    ((words.drop 45).take 7 = ["בְּכָל", "מָקוֹם", "אֵין", "מוֹכְרִין", "לָהֶם", "בְּהֵמָה", "גַסָּה."] ∧
     (words.drop 91).take 9 = ["פְּעָמִים", "שֶׁמּוֹכְרָהּ", "לוֹ", "לְנִיסָּיוֹן", "וְהוּא", "מַחֲזִירָהּ", "לְאַחַר", "ג׳", "יָמִים"]) ∧
    (saleForbidden true c = true ∧ (jewsAnimalWorked t true = true ↔ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases t <;> decide

end Talmud.SellingAnimalsToGentiles
