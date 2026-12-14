import VerifiedTalmud.Catalog
/-! 1:7:1–2. The first flag marks a priest. The second marks the bull as against the goat. A true flag marks a matter that carries an offering. Rabbi Yose son of Rabbi Bun then defends the other reading. -/
namespace Talmud.BullForThePriests
open Catalog

def paragraph1 : List String := ["משנה:", "אֶחָד", "יִשְׂרָאֵל", "וְאֶחָד", "כֹּהֲנִים", "וְאֶחָד", "כֹּהֵן", "מָשִׁיחַ.", "מַה", "בֵּין", "יִשְׂרָאֵל", "לַכֹּהֲנִים", "לְכֹהֵן", "מָשִׁיחַ", "אֶלָּא", "שֶׁדַּם", "הַפָּר", "מְכַפֵּר", "עַל", "הַכֹּהֲנִים", "עַל", "טוּמְאַת", "מִקְדָּשׁ", "וָקֳדָשָׁיו.", "רַבִּי", "שִׁמְעוֹן", "אוֹמֵר", "כְּשֵׁם", "שֶׁדַּם", "הַשָּעִיר", "הַנַּעֲשֶׂה", "בִפְנִים", "מְכַפֵּר", "עַל", "יִשְׂרָאֵל", "כָּךְ", "דַּם", "הַפָּר", "מְכַפֵּר", "עַל", "הַכֹּהֲנִים.", "כְּשֵׁם", "שֶׁוִּידּוּי", "שֶׁל", "שָׂעִיר", "הַמִּשְׁתַּלֵּחַ", "מְכַפֵּר", "עַל", "יִשְׂרָאֵל", "כָּךְ", "וִידּוּייוֹ", "שֶׁל", "פָּר", "מְכַפֵּר", "עַל", "הַכֹּהֲנִים:"]
def paragraph2 : List String := ["הלכה:", "אֶחָד", "יִשְׂרָאֵל", "וְאֶחָד", "כֹּהֲנִים", "כול׳.", "וְלֹא", "תַנִּינָן", "מָשִׁיחַ.", "וְלָמָּה", "לֹא", "תַנִּינָן", "מָשִׁיחַ.", "אִין", "תֵּימַר.", "בַּדָּבָר", "שֶׁאֵין", "בּוֹ", "חִיּוּב", "קָרְבָּן", "אֲנָן", "קַיָימִין.", "יְאוּת", "לֹא", "תַנִּינָן", "מָשִׁיחַ.", "אִין", "תֵּימַר.", "בַּדָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "חִיּוּב", "קָרְבָּן.", "לָמָּה", "לֹא", "תַנִּינָן", "מָשִׁיחַ.", "אַשְׁכַּח", "תַּנֵּי.", "בְּכֹהֵן", "מָשִׁיח.", "הָדָא", "אָמְרָה", "בַּדָּבָר", "שֶׁאֵין", "בּוֹ", "חִיּוּב", "קָרְבָּן", "אֲנָן", "קַיָימִין.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "וַאֲפִילוּ", "תֵימָא", "בַּדָּבָר", "שֶׁיֵשׁ", "בּוֹ", "חִיּוּב", "קָרְבָּן.", "נַעֲשֶׁה", "כְזָדוֹן.", "כְּמַה", "דְתֵימַר.", "בְּזָדוֹן", "צָרִיךְ", "כַּפָּרָה", "וְכַפָּרַת", "יוֹם", "הַכִּיפּוּרִים.", "וָכָא", "צָרִיךְ", "כַּפָּרָה", "וְכַפָּרַת", "יוֹם", "הַכִּיפּוּרִים."]

def words : List String := paragraph1 ++ paragraph2
abbrev atones (priest bull : Bool) := priest == bull
abbrev omitted (offeringDue : Bool) := !offeringDue

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((words.drop 24).take 3 = ["רַבִּי", "שִׁמְעוֹן", "אוֹמֵר"]) else
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 106).take 5 = ["אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן."]) else
  false

theorem textualCase (p b : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 35).take 6 = ["כָּךְ", "דַּם", "הַפָּר", "מְכַפֵּר", "עַל", "הַכֹּהֲנִים."]) ∧
    (atones p b = true ↔ p = b) := by
  refine ⟨by decide, ?_⟩
  cases p <;> cases b <;> decide

theorem consequence (o : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     (words.drop 71).take 7 = ["בַּדָּבָר", "שֶׁאֵין", "בּוֹ", "חִיּוּב", "קָרְבָּן", "אֲנָן", "קַיָימִין."]) ∧
    (omitted o = true ↔ o = false) := by
  refine ⟨by decide, ?_⟩
  cases o <;> decide

end Talmud.BullForThePriests
