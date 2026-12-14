import VerifiedTalmud.Catalog
/-! 15:3:9. The first flag records that he heard the owners had died. The second records Rabban Shimon ben Gamliel’s tradition equating the two classes; here it is false. With the two classes equated, he is not removed in either case. The third class, whose whereabouts are unknown, is outside this model. -/
namespace Talmud.CaptivesAndAbandonedProperty
open Catalog

def words : List String := ["הַיּוֹרֵד", "לְנִיכְסֵי", "אִשְׁתּוֹ", "וְנָתַן", "עֵינָיו", "בָּהּ", "לְגָרְשָׁהּ", "וְקָפַץ", "וְתָלַשׁ", "מִן", "הַקַּרְקַע", "הֲרֵי", "זֶה", "זָרִיז", "וְנִשְׂכָּר.", "הַיּוֹרֵד", "לְנִיכְסֵי", "שְׁבוּיִין", "וְשָׁמַע", "עֲלֵיהֶן", "שֶׁהֵן", "מְמַשְׁמְשִׁין", "וּבָאִין", "וְקָפַץ", "וְתָלַשׁ", "מִן", "הַקַּרְקַע", "הֲרֵי", "זֶה", "זָרִיז", "וְנִשְׂכָּר.", "וְאֵילּוּ", "הֵן", "נִיכְסֵי", "שְׁבוּיִים.", "כָּל", "שֶׁהָלַךְ", "אָבִיו", "אוֹ", "אָחִיו", "אוֹ", "אֶחָד", "מִכָּל", "הַמּוֹרִישִׁין", "אוֹתוֹ", "לִמְדִינַת", "הַיָּם", "וְשָׁמַע", "עֲלֵיהֶן", "שֶׁמֵּתוּ", "וְיָרַד", "לוֹ", "לְנַחֲלָה.", "אֲבָל", "נִיכְסֵי", "נְטוּשִׁין", "מוֹצִיאִין", "אוֹתָהּ", "מִיָּדוֹ.", "וְאֵילּוּ", "הֵן", "נִיכְסֵי", "נְטוּשִׁין.", "כָּל", "שֶׁהָלַךְ", "אָבִיו", "אוֹ", "אָחִיו", "אוֹ", "אֶחָד", "מִכָּל", "הַמּוֹרִישִׁין", "אוֹתוֹ", "לִמְדִינַת", "הַיָּם", "וְלֹא", "שָׁמַע", "עֲלֵיהֶן", "שֶׁמֵּתוּ", "וְיָרַד", "לוֹ", "לְנַחֲלָה.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "שָׁמַעְתִּי", "הוּא", "שְׁבוּיִים", "הוּא", "נְטוּשִׁים.", "אֲבָל", "נִיכְסֵי", "רְטוּשִׁין", "מוֹצִיאִין", "מִיָּדוֹ.", "וְאֵילּוּ", "הֵן", "נִיכְסֵי", "רְטוּשִׁין.", "כָּל", "שֶׁהָלַךְ", "אָבִיו", "אוֹ", "אָחִיו", "אוֹ", "אֶחָד", "מִכָּל", "הַמּוֹרִישִׁין", "אוֹתוֹ", "לִמְדִינַת", "הַיָּם", "וְאֵין", "יָדוּעַ", "אֵיכָן", "הוּא.", "שְׁמוּאֵל", "אָמַר", "שָׁבוּי", "זֶה", "שֶׁיָּצָא", "שֶׁלֹּא", "לְדַעַת.", "שֶׁאִילּוּ", "יָצָא", "לְדַעַת", "הָיָה", "מְצַוֵּיהוּ.", "נָטוּשׁ", "זֶה", "שֶׁיָּצָא", "לְדַעַת.", "תֵּדַע", "לָךְ", "שֶׁעִילָּה", "הָיָה", "רוֹצֶה", "לְהַבְרִיחוֹ", "מִנְּכָסָיו.", "הֲרֵי", "לְדַעַת", "יָצָא", "וְלֹא", "צִיוָּהוּ.", "רִבִּי", "אָחָא", "רִבִּי", "בָּא", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל.", "הַמְטַלְטְלִין", "אֵין", "בָּהֶן", "מִשּׁוּם", "נִיכְסֵי", "רְטוּשִׁין.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רַב", "יְהוּדָה.", "קָמָה", "עוֹמֶדֶת", "לְהִיקָּצֵר", "וּגְפָנִים", "עוֹמְדוֹת", "לְהִיבָּצֵר", "מִמְטַלְטְלִין", "הֵן.", "רַב", "שֵׁשֶׁת", "שָׁאַל.", "אִילֵּין", "דִּיקְלַיָּא", "דְבָבֶל", "דְּלָא", "צְרִיכִין", "מֻרְכָּבָא", "לֹא", "מִסְתַּבְּרָא", "מֵיעַבְּדִינָין", "כְּקָמָה", "עוֹבֶרֶת", "לְהִיקָּצֵר", "וּגְפָנִים", "עוֹבְרוֹת", "לְהִיבָּצֵר."]

abbrev removed (heardOfDeath equated : Bool) := !heardOfDeath && !equated

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 83).take 4 = ["רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 117).take 3 = ["שְׁמוּאֵל", "אָמַר", "שָׁבוּי"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 149).take 4 = ["רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 159).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rav-sheshet» then decide ((words.drop 174).take 3 = ["רַב", "שֵׁשֶׁת", "שָׁאַל."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 53).take 6 = ["אֲבָל", "נִיכְסֵי", "נְטוּשִׁין", "מוֹצִיאִין", "אוֹתָהּ", "מִיָּדוֹ."]) ∧
    (removed h false = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav-sheshet» = true ∧
     (words.drop 87).take 5 = ["שָׁמַעְתִּי", "הוּא", "שְׁבוּיִים", "הוּא", "נְטוּשִׁים."]) ∧
    (removed h true = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CaptivesAndAbandonedProperty
