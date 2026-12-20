import VerifiedTalmud.Catalog
/-! 1:2:13, 1:2:16, 1:2:28, 1:2:33. Separate signs from full adulthood in the first reading. The test concerns release alone. Tanḥuma in Huna’s name also offers a different distinction about money payable to the father. Distinguish the proposed early assignment of money from its legal capacity at that moment. The final reply takes the sister’s existing marriage as an impediment to early effect. Following Ammi’s report from Yoḥanan, model the additional component as the stated household assignment, with eligibility kept explicit in view of Abba bar Mamal’s priest case and the reference to Shimon. The earlier question about who writes the deed remains open. Restrict the calculation to these two release events on a common timeline. Being still in service under this test requires both events to be in the future. -/
namespace Talmud.DistinctGroundsForRelease
open Catalog

set_option maxRecDepth 4096

def paragraph13 : List String := ["וְיָצְאָה", "חִנָּם.", "אֵילּוּ", "יְמֵי", "הַבָּגְרוּת.", "אֵין", "כָּסֶף.", "אֵילּוּ", "הַסֵּימָנִין.", "וְיֹאמַר", "בְּאַחַת", "מֵהֶם.", "אִילּוּ", "נֶאֱמַר", "בְּאַחַת", "מֵהֶן", "הָיִיתִי", "אוֹמֵר.", "אִם", "בְּסֵימָנִים", "הִיא", "יוֹצְאָה", "לֹא", "כָּל", "שֶׁכֵּן", "בִּימוֹת", "הַבֶּגֶר.", "אִילּוּ", "כֵן", "הָיִיתִי", "אוֹמֵר.", "הֵן", "הֵן", "יְמוֹת", "הַבֶּגֶר.", "וְהַדִּין", "נוֹתֵן.", "הוֹאִיל", "וְהִיא", "יוֹצְאָה", "מֵרְשׁוּת", "הָאָב", "וְיוֹצְאָה", "מֵרְשׁוּת", "הָאָדוֹן.", "מַה", "מֵרְשׁוּת", "הָאָב", "אֵינָהּ", "יוֹצְאָה", "אֶלָּא", "בְּסֵימָנִין.", "אַף", "מֵרְשׁוּת", "הָאָדוֹן", "לֹא", "תֵצֵא", "אֶלָּא", "בְּסֵימָנִין.", "לְפוּם", "כֵּן", "צָרַךְ", "מֵימַר.", "וְיָצְאָה", "חִנָּם.", "אֵילּוּ", "יְמֵי", "הַבֶּגֶר.", "אֵין", "כָּסֶף.", "אֵילּוּ", "הַסֵּימָנִין.", "אוֹ", "חֲלִיף.", "רִבִּי", "תַנְחוּמָא", "בְשֵׁם", "רִבִּי", "חוּנָה.", "אֵין", "כָּסֶף.", "בְּכָל", "מָקוֹם", "שֶׁיֵּשׁ", "כֶּסֶף", "לָאָב", "אֵין", "כֶּסֶף", "לָאָדוֹן."]
def paragraph16 : List String := ["הָיָה", "נָשׂוּי", "אֶת", "אֲחוֹתָהּ", "וּמֵתָה.", "מָאן", "דְּאָמַר.", "בְּסוֹף", "נִיתַּן", "כֶּסֶף", "לְיִיעוּדִים.", "צְרִיכָה", "כֶּסֶף", "אַחֵר.", "וּמָאן", "דְּאָמַר.", "מִשָּׁעָה", "רִאשׁוֹנָה", "נִיתַּן", "כֶּסֶף", "לְיִיעוּדִים.", "אֵינָהּ", "צְרִיכָה", "כֶּסֶף", "אַחֵר.", "אֲפִילוּ", "כְּמָאן", "דְּאָמַר.", "מִשָּׁעָה", "רִאשׁוֹנָה", "נִיתַּן", "כֶּסֶף", "לְיִיעוּדִים", "צְרִיכָה", "כֶּסֶף", "אַחֵר.", "לָמָּה.", "כָּל", "עַמָּא", "מוֹדֵיי", "שֶׁאֵין", "קִידּוּשִׁין", "תוֹפְסִין", "בָּעֲרָיוֹת."]
def paragraph28 : List String := ["כְּתִיב", "וְהִגִּישׁוֹ", "אֲדוֹנָיו", "אֶל", "הָאֱלֹהִים", "וְהִגִּישׁוֹ", "אֶל", "הַדֶּלֶת", "וגו׳.", "הָא", "כֵיצַד.", "זֶה", "שֶׁהוּא", "נִמְכַּר", "בְּבֵית", "דִּין", "וְהִגִּישׁוֹ", "אֲדוֹנָיו", "אֶל", "הָאֱלֹהִים.", "וְזֶה", "שֶׁהוּא", "מוֹכֵר", "אֶת", "עַצְמוֹ", "וְהִגִּישׁוֹ", "אֶל", "הַדֶּלֶת.", "רִבִּי", "אִמִּי", "בְּעָא.", "פְּשִׁיטָא", "זֶה", "שֶׁהוּא", "נִמְכַּר", "בְּבֵית", "דִּין", "בֵּית", "דִּין", "כּוֹתְבִין", "שְׁטָרוֹ.", "זֶה", "שֶׁהוּא", "מוֹכֵר", "אֶת", "עַצְמוֹ", "מִי", "כוֹתֵב", "אֶת", "שְׁטָרוֹ.", "כְּתִיב", "לֹא", "יִקְשֶׁה", "בְעֵינֶיךָ", "בְּשַׁלֵּחֲךָ", "אוֹתוֹ", "חָפְשִׁי", "מֵעִמָּךְ", "כִּי", "מִשְׁנֶה", "שְׂכַר", "שָׂכִיר", "עֲבָדְךָ", "שֵׁשׁ", "שָׁנִים.", "שָׂכִיר", "עוֹבֵד", "בַּיּוֹם", "וְאֵינוֹ", "עוֹבֵד", "בַּלַּיְלָה.", "עֶבֶד", "עִבְרִי", "עוֹבֵד", "בֵּין", "בַּיּוֹם", "בֵּין", "בַּלַּיְלָה.", "כְּתִיב", "לֹא", "יִרְדֶּנּוּ", "בְּפֶרֶךְ", "לְעֵינֶיךָ.", "וְאַתְּ", "אוֹמֵר", "אָכֵן.", "רִבִּי", "אִמִּי", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "רַבּוֹ", "מַשִּׂיאוֹ", "אִשָּׁה", "כְנַעֲנִית", "וְנִמְצָא", "עוֹבֵד", "בֵּין", "בַּיּוֹם", "בֵּין", "בַּלַּיְלָה.", "רִבִּי", "בָּא", "בַּר", "מָמָל", "בְּעָא", "קוֹמֵי", "רִבִּי", "אִמִּי.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיָה", "קוֹנֶה", "כֹהֵן.", "אָמַר", "לֵיהּ.", "וְיִשְׂרָאֵל", "לֹא", "הֵיתֵר", "מִכְּלַל", "אִיסּוּר", "הוּא.", "כְּרִבִּי", "שִׁמְעוֹן", "רִבִּי", "בָּא", "בַּר", "מָמָל", "כָּאן", "חָזַר", "בֵּיהּ."]
def paragraph33 : List String := ["וְקוֹנֶה", "אֶת", "עַצְמוֹ", "בַּיּוֹבֵל.", "דִּכְתִיב", "וְיָצָא", "בַּיּוֹבֵל", "הוּא", "וּבָנָיו", "עִמּוֹ.", "וּבְמִיתַת", "הָאָדוֹן.", "דִּכְתִיב", "וְהָיָה", "לְךָ", "עֶבֶד", "עוֹלָם.", "כָּל", "יְמֵי", "עוֹלָמוֹ", "שֶׁלָּאָדוֹן."]
def words : List String := paragraph13 ++ paragraph16 ++ paragraph28 ++ paragraph33

def twoGrounds (signs adult : Bool) := signs || adult
def newMoney (paidEarly forbiddenThen : Bool) := !paidEarly || forbiddenThen
def service (day eligible assignment : Bool) := (day, eligible && assignment)
def stopTime (jubilee death : Nat) := min jubilee death

def inPassage (p : Person) : Bool :=
  if p = «rabbi-tanhuma-b-abba» then decide ((words.drop 74).take 2 = ["רִבִּי", "תַנְחוּמָא"]) else
  if p = «rebbi-huna» then decide ((words.drop 76).take 3 = ["בְשֵׁם", "רִבִּי", "חוּנָה."]) else
  if p = «rabbi-ammi» then decide ((words.drop 161).take 3 = ["רִבִּי", "אִמִּי", "בְּעָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 221).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rebbi-abba-b-rebbi-mamal» then decide ((words.drop 234).take 4 = ["רִבִּי", "בָּא", "בַּר", "מָמָל"]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 255).take 2 = ["כְּרִבִּי", "שִׁמְעוֹן"]) else
  false

theorem twoPhrases (s a : Bool) :
    (inPassage «rabbi-tanhuma-b-abba» = true ∧
     inPassage «rebbi-huna» = true ∧
     (words.drop 0).take 9 = ["וְיָצְאָה", "חִנָּם.", "אֵילּוּ", "יְמֵי", "הַבָּגְרוּת.", "אֵין", "כָּסֶף.", "אֵילּוּ", "הַסֵּימָנִין."] ∧
     (words.drop 81).take 8 = ["בְּכָל", "מָקוֹם", "שֶׁיֵּשׁ", "כֶּסֶף", "לָאָב", "אֵין", "כֶּסֶף", "לָאָדוֹן."]) ∧
    (twoGrounds s a ≠ a ↔ s = true ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases a <;> decide

theorem priorDisqualification (p : Bool) :
    ((words.drop 89).take 5 = ["הָיָה", "נָשׂוּי", "אֶת", "אֲחוֹתָהּ", "וּמֵתָה."] ∧
     (words.drop 117).take 8 = ["מִשָּׁעָה", "רִאשׁוֹנָה", "נִיתַּן", "כֶּסֶף", "לְיִיעוּדִים", "צְרִיכָה", "כֶּסֶף", "אַחֵר."] ∧
     (words.drop 129).take 4 = ["שֶׁאֵין", "קִידּוּשִׁין", "תוֹפְסִין", "בָּעֲרָיוֹת."]) ∧
    ((newMoney p true = true) ∧ (newMoney p true ≠ newMoney p false ↔ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem dayAndNight (d e a : Bool) :
    (inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-abba-b-rebbi-mamal» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 174).take 9 = ["זֶה", "שֶׁהוּא", "מוֹכֵר", "אֶת", "עַצְמוֹ", "מִי", "כוֹתֵב", "אֶת", "שְׁטָרוֹ."] ∧
     (words.drop 198).take 6 = ["שָׂכִיר", "עוֹבֵד", "בַּיּוֹם", "וְאֵינוֹ", "עוֹבֵד", "בַּלַּיְלָה."] ∧
     (words.drop 224).take 4 = ["רַבּוֹ", "מַשִּׂיאוֹ", "אִשָּׁה", "כְנַעֲנִית"] ∧
     (words.drop 242).take 5 = ["הַגַּע", "עַצְמָךְ", "שֶׁהָיָה", "קוֹנֶה", "כֹהֵן."] ∧
     (words.drop 255).take 9 = ["כְּרִבִּי", "שִׁמְעוֹן", "רִבִּי", "בָּא", "בַּר", "מָמָל", "כָּאן", "חָזַר", "בֵּיהּ."]) ∧
    (service d e a ≠ (d,false) ↔ e = true ∧ a = true) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases e <;> cases a <;> decide

theorem twoLimits (t j d : Nat) :
    ((words.drop 264).take 4 = ["וְקוֹנֶה", "אֶת", "עַצְמוֹ", "בַּיּוֹבֵל."] ∧
     (words.drop 274).take 2 = ["וּבְמִיתַת", "הָאָדוֹן."] ∧
     (words.drop 281).take 4 = ["כָּל", "יְמֵי", "עוֹלָמוֹ", "שֶׁלָּאָדוֹן."]) ∧
    ((t < stopTime j d ↔ t < j ∧ t < d) ∧ (stopTime j d = j ↔ j ≤ d)) := by
  refine ⟨by decide, ?_⟩
  unfold stopTime
  omega

end Talmud.DistinctGroundsForRelease
