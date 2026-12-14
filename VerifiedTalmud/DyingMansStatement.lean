import VerifiedTalmud.Catalog
/-! 3:8:2–3. The first flag is true for “I betrothed my daughter” and false for “my daughter was betrothed.” He could divorce his wife. Rav and Shmuel accept the statement for that reason and Rabbi Yoḥanan does not. -/
namespace Talmud.DyingMansStatement
open Catalog

def paragraph2 : List String := ["הלכה:", "קִידַּשְׁתִּי", "אֶת", "בִּתִּי", "הַקְּטַנָּה", "כול׳.", "קִידַּשְׁתִי", "אֶת", "בִּתִּי.", "הַקְּטַנּוֹת", "בִּכְלָל", "הַגְּדוֹלוֹת", "אֵינָן", "בִּכְלָל.", "נִתְקַדְּשָׁה", "בִתִּי.", "אֲפִילוּ", "קְטַנּוֹת", "אֵינָן", "בִּכְלָל.", "גֵּירַשְׁתִּי", "אֶת", "בִּתִּי.", "הַקְּטַנּוֹת", "בִּכְלָל", "וְהַגְּדוֹלוֹת", "אֵינָן", "בִּכְלָל.", "נִתְגָּרְשָׁה", "בִתִּי.", "אֲפִילוּ", "קְטַנּוֹת", "אֵינָן", "בִּכְלָל.", "קִידַּשְׁתִּיהָ", "לְאֶחָד", "מִן", "הַפְּסוּלִין", "לָהּ.", "נֶאֱמָן.", "הִבְעַלְתִּיהָ", "לְאֶחָד", "מִכָּל", "הַפְּסוּלִין", "לָהּ.", "אֵינוֹ", "נֶאֱמָן.", "נִשְׁבֵּית", "וּפְדִיתִיהָ.", "בֵּין", "שֶׁהִיא", "קְטַנָּה", "וּבֵין", "שֶׁהִיא", "גְדוֹלָה", "אוֹ", "שֶׁנִּבְעֲלָה", "לְאֶחָד", "מִן", "הַפְּסוּלִין", "לָהּ.", "לֹא", "כָל", "הֵימֵינוֹ", "לְפוֹסְלָהּ."]
def paragraph3 : List String := ["כֵּינִי", "מַתְנִיתָה.", "שֶׁאָמַר", "בִּשְׁעַת", "מִיתָתוֹ.", "יֵשׁ", "לִי", "בָנִים.", "נֶאֱמָן.", "יֵשׁ", "לִי", "אַחִים.", "אֵינוֹ", "נֶאֱמָן.", "רַב", "אָמַר.", "מֵאַחַר", "שֶׁבְּיָדוֹ", "לְגָרֵשׁ", "נֶאֱמָן.", "מִילְּתֵיהּ", "דִּשְׁמוּאֵל", "אָמְרָה", "כֵן.", "חַד", "פַּרְסָאָה", "מִידְמָךְ", "אָמַר", "לוֹן.", "הָבוּ", "לְאִיתְתֵיהּ", "דְּהַהוּא", "גַבְרָא", "גִּיטָא.", "אָמְרוֹן", "לֵיהּ.", "וְלָמָּה.", "בְּגִין", "הַהוּא", "אָחוּךְ", "עֲלִיבָא.", "כַּד", "דְּמָךְ", "אָתָא", "עוֹבְדָא", "קוֹמֵי", "שְׁמוּאֵל.", "אָמַר.", "מֵאַחַר", "שֶׁיֵּשׁ", "בְּיָדוֹ", "לְגָרֵשׁ", "נֶאֱמָן.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "אֵינוֹ", "נֶאֱמָן.", "נְחַת", "עוּלָּא", "לְתַמָּן", "וְאָמַר", "בְּשֵם", "רִבִּי", "יוֹחָנָן", "וְחָבְרוֹן", "עֲלוֹי.", "הַגַּע", "עַצְמָךְ", "שֶׁהָיָה", "כֹהֶן."]

def words : List String := paragraph2 ++ paragraph3
abbrev inStatement (fatherActed minor : Bool) := fatherActed && minor
abbrev believed (canDivorce yohananView : Bool) := canDivorce && !yohananView

def inPassage (p : Person) : Bool :=
  if p = «rav» then decide ((words.drop 79).take 2 = ["רַב", "אָמַר."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 110).take 2 = ["קוֹמֵי", "שְׁמוּאֵל."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 118).take 3 = ["רִבִּי", "יוֹחָנָן", "אָמַר."]) else
  if p = «ulla» then decide ((words.drop 124).take 1 = ["עוּלָּא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 14).take 6 = ["נִתְקַדְּשָׁה", "בִתִּי.", "אֲפִילוּ", "קְטַנּוֹת", "אֵינָן", "בִּכְלָל."]) ∧
    (inStatement f true = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (y : Bool) :
    (inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «ulla» = true ∧
     (words.drop 81).take 4 = ["מֵאַחַר", "שֶׁבְּיָדוֹ", "לְגָרֵשׁ", "נֶאֱמָן."]) ∧
    (believed true y = true ↔ y = false) := by
  refine ⟨by decide, ?_⟩
  cases y <;> decide

end Talmud.DyingMansStatement
