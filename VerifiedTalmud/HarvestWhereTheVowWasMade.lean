import VerifiedTalmud.Catalog
/-! 8:4:1, 8:4:3, 8:4:4. Assume the first bringing in precedes or coincides with putting away the knives. Compare both restrictions from the beginning of the event day. Use the distinction of regions to leave the southern date independent. The verse mentions the end of the harvest and does not fix the onset of the southern season. Use the Galilean origin despite the subsequent move. Gamliel the Twin’s exchange with Ba bar Zavda likewise distinguishes a claim about one place from a wider claim. No inference about ripening dates is drawn from the raisin load. -/
namespace Talmud.HarvestWhereTheVowWasMade
open Catalog

def paragraph1 : List String := ["משנה:", "עַד", "הַקַּיִץ", "עַד", "שֶׁיְּהֵא", "הַקַּיִץ", "עַד", "שֶׁיַּתְחִילוּ", "הָעָם", "לְהַכְנִיס", "בַּכַּלְכָּלוֹת.", "עַד", "שֶׁיַּעֲבוֹר", "הַקַּיִץ", "עַד", "שֶׁיַּכְפִּילוּ", "הַמַּקְצוּעוֹת.", "עַד", "הַקָּצִיר", "עַד", "שֶׁיַּתְחִילוּ", "הָעָם", "לִקְצוֹר", "קְצִיר", "חִטִּים", "אֲבָל", "לֹא", "קְצִיר", "שֶׁל", "שְׂעוֹרִים", "הַכֹּל", "לְפִי", "מְקוֹם", "נִדְרוֹ.", "אִם", "הָיָה", "בָהָר", "בָּהָר", "וְאִם", "הָיָה", "בַבִּקְעָה", "בַּבִּקְעָה."]
def paragraph3 : List String := ["עַד", "הַקָּצִיר.", "כְּתִיב.", "עַד", "כְּלוֹת", "קְצִיר", "הַשְּׂעוֹרִים", "וּקְצִיר", "הַחִטִּים", "וְאַתְּ", "אֲמַר", "כֵּן.", "מַה", "דְּהוּא", "קִרְיָיא", "בַּדָּרוֹם", "הִיא.", "מַתְנִיתָא", "בַּגָּלִיל."]
def paragraph4 : List String := ["נָדַר", "מִן", "הַקַּיִץ", "בַּגָּלִיל", "וְיוֹרֵד", "לוֹ", "לַעֲמָקִים.", "אַף", "עַל", "פִּי", "שֶׁבִּיכֵּר", "קַיִץ", "בָּעֲמָקִים", "אָסוּר", "עַד", "שֶׁיְּבַכֵּר", "בַּגָּלִיל."]
def context8s4p2 : List String := ["הלכה:", "עַד", "הַקַּיִץ", "עַד", "שֶׁיְּהֵא", "הַקַּיִץ", "כול׳.", "כַּלְכָּלוֹת.", "מַה.", "כַּלכָּלוֹת", "שֶׁלַּתְּאֵינִים.", "כַּלכָּלוֹת", "שֶׁלָּעֲנָבִים.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "עַד", "שֶׁיְּקַפְּלוּ", "הַמַּקְצוּעוֹת.", "אִית", "לָךְ", "מֵימַר.", "מַקְצוֹעוֹת", "תְּאֵנִים", "וְלֹא", "מַקְצוֹעוֹת", "עֲנָבִים.", "נִישְׁמְעִינָהּ", "מִן", "הָדָא.", "חַד", "טְעִין", "צִימּוּקִין", "עָאַל", "לְטִיבֵּרִיָּא.", "שָׁאַל", "גַּמְלִיאֵל", "זוּגָא", "לְרִבִּי", "בָּא", "בַּר", "זַבְדָּא.", "אָמַר", "לֵיהּ.", "אֵין", "כָּל", "אֶרֶץ", "יִשְׂרָאֵל", "עוֹשָׂה", "מַשּׂאוּי", "אֶחָד", "צִימּוּקִין.", "אֶלָּא", "כֵן", "אָמַר", "לֵיהּ.", "אֵין", "מָקוֹם", "בְּאֶרֶץ", "יִשְׂרָאֵל", "עוֹשֶׂה", "מַשּׂוּי", "אֶחָד", "צִימּוּקִין."]
def words : List String := paragraph1 ++ paragraph3 ++ paragraph4

def bound (day event : Nat) := day < event
def grain (galilee : Bool) (_barley wheat southern : Nat) :=
  if galilee then wheat else southern
def figDate (fromHill : Bool) (hill valley : Nat) :=
  if fromHill then hill else valley

def inPassage (p : Person) : Bool :=
  if p = «gamliel-the-twin» then decide ((context8s4p2.drop 35).take 3 = ["שָׁאַל", "גַּמְלִיאֵל", "זוּגָא"]) else
  if p = «rebbi-abba-b-zavida» then decide ((context8s4p2.drop 38).take 4 = ["לְרִבִּי", "בָּא", "בַּר", "זַבְדָּא."]) else
  false

theorem basketsAndKnives (a b d : Nat) :
    ((words.drop 6).take 5 = ["עַד", "שֶׁיַּתְחִילוּ", "הָעָם", "לְהַכְנִיס", "בַּכַּלְכָּלוֹת."] ∧
     (words.drop 11).take 6 = ["עַד", "שֶׁיַּעֲבוֹר", "הַקַּיִץ", "עַד", "שֶׁיַּכְפִּילוּ", "הַמַּקְצוּעוֹת."]) ∧
    (a ≤ b → ((¬bound d a ∧ bound d b) ↔ a ≤ d ∧ d < b) ∧ (bound d a → bound d b)) := by
  refine ⟨by decide, ?_⟩
  unfold bound
  omega

theorem geographyOfGrain (b d w s : Nat) :
    ((words.drop 45).take 6 = ["עַד", "כְּלוֹת", "קְצִיר", "הַשְּׂעוֹרִים", "וּקְצִיר", "הַחִטִּים"] ∧
     (words.drop 54).take 7 = ["מַה", "דְּהוּא", "קִרְיָיא", "בַּדָּרוֹם", "הִיא.", "מַתְנִיתָא", "בַּגָּלִיל."]) ∧
    (b ≤ d → d < w → ¬bound d b ∧ bound d (grain true b w s) ∧ (bound d (grain false b w s) ↔ d < s)) := by
  refine ⟨by decide, ?_⟩
  simp [bound, grain] <;> omega

theorem noSubstitution (d h v : Nat) :
    (inPassage «gamliel-the-twin» = true ∧
     inPassage «rebbi-abba-b-zavida» = true ∧
     (context8s4p2.drop 56).take 8 = ["אֵין", "מָקוֹם", "בְּאֶרֶץ", "יִשְׂרָאֵל", "עוֹשֶׂה", "מַשּׂוּי", "אֶחָד", "צִימּוּקִין."] ∧
     (words.drop 68).take 10 = ["אַף", "עַל", "פִּי", "שֶׁבִּיכֵּר", "קַיִץ", "בָּעֲמָקִים", "אָסוּר", "עַד", "שֶׁיְּבַכֵּר", "בַּגָּלִיל."]) ∧
    ((bound d (figDate true h v) ∧ ¬bound d (figDate false h v)) ↔ v ≤ d ∧ d < h) := by
  refine ⟨by decide, ?_⟩
  simp [bound, figDate] <;> omega

end Talmud.HarvestWhereTheVowWasMade
