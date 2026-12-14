import VerifiedTalmud.Catalog
/-! 4:8:15. The flags record that the owner was reported dead and that his whereabouts are known. He equates the abandoned with captives and removes the relative only from the property of those whose place is unknown. The Rabban Shimon ben Gamliel of this baraita is taken as the second of that name. The flags record that the owner left of his own will and that he left instructions for the relative. -/
namespace Talmud.CaptivesAbandonedAndLost
open Catalog

def words : List String := ["הַיּוֹרֵד", "לְנִיכְסֵי", "אִשְׁתּוֹ", "וְנָתַן", "עֵינָיו", "בָּהּ", "לְגָרְשָׁהּ", "וְקָפַץ", "וְתָלַשׁ", "מִן", "הַקַּרְקַע", "הֲרֵי", "זֶה", "זָרִיז", "וְנִשְׂכָּר.", "הַיּוֹרֵד", "לְנִיכְסֵי", "שְׁבוּיִין", "וְשָׁמַע", "עֲלֵיהֶן", "שֶׁהֵן", "מְמַשְׁמְשִׁין", "וּבָאִין", "וְקָפַץ", "וְתָלַשׁ", "מִן", "הַקַּרְקַע", "הֲרֵי", "זֶה", "זָרִיז", "וְנִשְׂכָּר.", "אֵילּוּ", "הֵן", "נִיכְסֵי", "שְׁבוּיִין.", "כָּל", "שֶׁהָלַךְ", "אָבִיו", "אוֹ", "אָחִיו", "אוֹ", "אֶחָד", "מִכָּל", "הַמּוֹרִישִׁין", "אוֹתוֹ", "לִמְדִינַת", "הַיָּם", "נִשְׁמַע", "עֲלֵיהֶן", "שֶׁמֵּתוּ", "וְיָרַד", "לְנַחֲלָה.", "אֲבָל", "נִיכְסֵי", "נְטוּשִׁין", "מוֹצִיאִין", "מִיָּדוֹ.", "וְאֵילּוּ", "הֵן", "נִיכְסֵי", "נְטוּשִׁין.", "כָּל", "שֶׁהָלַךְ", "אָבִיו", "אוֹ", "אֶחָד", "מִכָּל", "הַמּוֹרִישִׁין", "אוֹתוֹ", "לִמְדִינַת", "הַיָּם", "וְלֹא", "שָׁמַע", "עֲלֵיהֶן", "שֶׁמֵּתוּ", "וְיָרַד", "לוֹ", "לְנַחֲלָה.", "אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל.", "שָׁמַעְתִּי", "הֵן", "שְׁבוּיִין", "הֵן", "נְטוּשִׁין.", "אֲבָל", "נִיכְסֵי", "רְטוּשִׁין", "מוֹצִיאִין", "מִיָּדוֹ.", "וְאֵילּוּ", "הֵן", "נִיכְסֵי", "רְטוּשִׁין.", "כָּל", "שֶׁהָלַךְ", "אָבִיו", "אוֹ", "אָחִיו", "אוֹ", "אֶחָד", "מִכָּל", "הַמּוֹרִישִׁין", "אוֹתוֹ", "לִמְדִינַת", "הַיָּם", "וְאֵין", "יָדוּעַ", "הֵיכָן", "הֵם.", "שְׁמוּאֵל", "אָמַר.", "שָׁבוּי", "זֶה", "שֶׁיָּצָא", "שֶׁלֹּא", "לְדַעַת.", "שֶׁאִילּוּ", "לְדַעַת", "יָצָא", "הָיָה", "מְצַוֵּיהוּ.", "נָטוּשׁ", "זֶה", "שֶׁיָּצָא", "לְדַעַת.", "תֵּדַע", "לָךְ", "שֶׁ[עִילָּה]", "הָיָה", "רוֹצֶה", "לְהַבְרִיחוֹ", "מִנְּכָסָיו.", "שֶׁהֲרֵי", "לְדַעַת", "יָצָא", "וְלֹא", "צִיוָוהוּ.", "רִבִּי", "בָּא", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל.", "הַמְטַלְטְלִין", "אֵין", "בָּהֶן", "מִשּׁוּם", "נִיכְסֵי", "רְטוּשִׁין.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רַב.", "אִילֵּין", "דִּיקְלַיָּא", "דְבָבֶל", "דְּלָא", "צְרִיכִין", "מֻרְכָּבָא", "לֹא", "מִסְתַּבְּרָא", "מֵיעַבְּדִינוּן", "כְּקָמָה", "עוֹמֶדֶת", "לִקְצוֹר", "וּגְפָנִים", "עוֹמְדוֹת", "לִבְצוֹר."]

abbrev removed (heardDead whereKnown : Bool) := !heardDead && !whereKnown
abbrev abandoned (leftWillingly gaveInstructions : Bool) := leftWillingly && !gaveInstructions

def inPassage (p : Person) : Bool :=
  if p = «rabban-shimon-b-gamliel-(ii)» then decide ((words.drop 78).take 5 = ["אָמַר", "רַבָּן", "שִׁמְעוֹן", "בֶּן", "גַּמְלִיאֵל."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 113).take 2 = ["שְׁמוּאֵל", "אָמַר."]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 143).take 4 = ["רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 153).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rav» then decide ((words.drop 157).take 2 = ["בְשֵׁם", "רַב."]) else
  false

theorem textualCase (h w : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 83).take 5 = ["שָׁמַעְתִּי", "הֵן", "שְׁבוּיִין", "הֵן", "נְטוּשִׁין."]) ∧
    (removed h w = true ↔ h = false ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases w <;> decide

theorem consequence (l i : Bool) :
    (inPassage «rabban-shimon-b-gamliel-(ii)» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rav» = true ∧
     (words.drop 136).take 5 = ["שֶׁהֲרֵי", "לְדַעַת", "יָצָא", "וְלֹא", "צִיוָוהוּ."]) ∧
    (abandoned l i = true ↔ l = true ∧ i = false) := by
  refine ⟨by decide, ?_⟩
  cases l <;> cases i <;> decide

end Talmud.CaptivesAbandonedAndLost
