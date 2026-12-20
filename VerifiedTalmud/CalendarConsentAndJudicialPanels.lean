import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:2:15, 1:2:16, 1:2:22, 1:2:24, 1:2:35, 1:2:37, 1:2:38, 1:2:42, 1:2:45. Abba bar Zavda transmits Rav’s explanation of Elazar ben Tzadok. A heavenly response is required on observation of an earthly declaration. The converse is left open. Elazar quotes Ḥanina about the transfer and Simon asks about retaining a sign. Represent Judea by true and Dan by false. A divided town can meet the two assignments but a uniform one cannot. In the exchange about Lydda the sight of Aḥa and Yehuda ben Pazi prompts the objection to disparaging the local scholars. The next passage expressly preserves an intercalation made in a disfavored year. Under the duration rule test the number of whole months added independently of that timing issue. Model urgency in a famine as the one defeater considered in the question about Elisha. Hold the other calendar conditions fixed. Hoshaia warns the witnesses of consequences for rent. Abuna and Abin discuss age boundaries. Model the calendar shift alone in day units. The parenthesized alternative in the translation of the final clause remains open. No biological inference is assumed. Read the local term as ordination. As a counting model, require disjoint panels for simultaneous appointments. Each group needs three judges. The model makes no claim about reusing a judge at another time. Abba’s examples run from Yoḥanan ben Zakkai to the students of Akiva. Compare the two later institutional rules. True in the first argument denotes the court acting and false the patriarch acting. The other argument records assent by the opposite side. Read Zeira’s question to Ammi against the preceding comparison by Yoḥanan and La about excess redemption money. Use an actual inquiry as a precondition for recording denial. Leave the effect of an established denial on redemption undecided. For Pazi’s announcement and Ulla’s exemptions keep publicity separate from Abba bar Kahana’s question about valuation. The nine and a priest refer here to the free person. In the report through Ḥanania and Rav, the grandson of Elazar ben Parta reminds Rabbi of the condition for the decision following Gamliel. -/
namespace Talmud.CalendarConsentAndJudicialPanels
open Catalog

set_option maxRecDepth 4096

def paragraph15 : List String := ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא", "בְשֵׁם", "רַב.", "טַעֲמָא", "דְּרִבִּי", "לָעְזָר", "בֵּירִבִּי", "צָדוֹק", "בְּשָׁעָה", "שֶׁרוֹאִין", "בֵּית", "דִּין", "שֶׁלְּמַעֲלָן", "בֵּית", "דִּין", "שֶׁלְּמַטָּן", "שֶׁמְקַדְּשִׁין", "אוֹתוֹ", "גַּם", "הֵם", "מְקַדְּשִׁין", "אוֹתוֹ."]
def paragraph16 : List String := ["רִבִּי", "לָעְזָר", "בְּשֵׁם", "רִבִּי", "חֲנִינָה.", "מַעֲשֶׂה", "בִּעֶשְׂרִים", "וְאַרְבַּע", "קְרִיּוֹת", "שֶׁלְּבֵית", "רִבִּי", "שֶׁנִּכְנְסוּ", "לְעַבֵּר", "שָׁנָה", "בְלוֹד", "וְנִכְנְסָה", "בָהֶן", "עַיִן", "רַע", "וָמֵתוּ", "כוּלָּם", "בְּפֶרֶק", "אֶחָד.", "מֵאוֹתָהּ", "שָָָׁעָה", "עַקְּרוּהָ", "מִיהוּדָה", "וּקְבָעוּהָ", "בַגָּלִיל.", "בְּעַיּוֹן", "מִיעֲקֵר", "אַף", "אָהֵן", "סֵימָנָא.", "אֲמַר", "לוֹן", "רִבִּי", "סִימוֹן.", "אֵין", "אָנוּ", "מַנִּיחִין", "בִּיהוּדָה", "אֲפִילוּ", "זֶכֶר.", "וַהֲרֵי", "מָצִינוּ", "שֶׁקִּידְּשׁוּ", "אֶת", "הַשָּׁנָה", "בְבַעֲלָת.", "הָדָא", "בַעֲלָת", "זִימְנִין", "מִיְּהוּדָה", "וְזִימְנִין", "מִדָּן.", "אֶלְתְּקֵא", "וְגִבְּתוֹן", "וּבַעֲלָת", "הֲרֵי", "הֵן", "מִיְּהוּדָה.", "בַּעֲלָה", "וְעִיִּים", "וָעָצֶם", "הֲרֵי", "מִדָּן.", "וַהֲרֵי", "מָצִינוּ", "שֶׁקִּידְּשׁוּ", "אֶת", "הַשָּׁנָה", "בְבַעֲלָת.", "מֵימַר.", "בָּתִּים", "מֵיְּהוּדָה", "וְשָׂדוֹת", "מִדָּן.", "רִבִּי", "יִרְמְיָה", "בְעָא", "קוֹמֵי", "רִבִּי", "זְעִירָא.", "וְלוֹד", "לָאו", "מִיְּהוּדָה", "הִיא.", "אָמַר", "לֵיהּ", "אִין.", "וּמִפְּנֵי", "מַה", "אֵין", "מְעַבְּרִין", "בָּהּ.", "אָמַר", "לֵיהּ.", "שֶׁהֵן", "גַּסֵּי", "רוּחַ", "וּמְעוּטֵי", "תוֹרָה.", "הֲפִיךְ", "אַפּוֹי", "וַחֲמָא", "רִבִּי", "אָחָא", "וְרִבִּי", "יוּדָה", "בֶּן", "פָּזִי.", "אָמַר", "לֵיהּ.", "אִיטָה", "עֲבַדְתָּנִי", "מְבַזֶּה", "רַבָּנִן."]
def paragraph22 : List String := ["אֵין", "מְעַבְּרִין", "לַשָּׁנָה", "לֹא", "פָחוּת", "מֵחוֹדֶשׁ", "וְלֹא", "יוֹתֵר", "עַל", "חוֹדֶשׁ.", "וְאִם", "עִיבְּרוּהָ", "אֵינָהּ", "מְעוּבֶּרֶת."]
def paragraph24 : List String := ["הָיָה", "רִבִּי", "מֵאִיר", "אוֹמֵר.", "הֲרֵי", "הוּא", "אוֹמֵר.", "וְאִישׁ", "בָּא", "מִבַּעַל", "שָׁלִישָׁה", "וַיָּבֵא", "לְאִישׁ", "הָאֱלֹהִים", "לֶחֶם", "בִּכּוּרִים", "עֶשְׂרִים", "לֶחֶם", "וגו׳.", "וְהוֹאִיל", "וְהָיְתָה", "הַשָּׁנָה", "צְרִיכָה", "לְהִתְעַבֵּר", "מִפְּנֵי", "מַה", "לֹא", "עִיבְּרָהּ", "אֱלִישָׁע.", "אֶלָּא", "מְלַמֵּד", "שֶׁהָיוּ", "שְׁנֵי", "רְעָבוֹן", "וְהָיוּ", "קוֹפְצִים", "לַגְּרָנוֹת."]
def paragraph35 : List String := ["רִבִּי", "הוֹשַׁעְיָה", "כַּד", "הֲוָה", "מְקַבְּל", "שַׂהֲדַיָיא", "בְעֵינֵי", "טָב", "הֲוָה", "אֲמַר", "לוֹן.", "הֱיוּ", "יוֹדְעִין", "כַּמָּה", "עֵדוּת", "יוֹצֵא", "מִפִּיכֶם.", "כַּמָּה", "שְׂכַר", "בָּתִּים", "יוֹצֵא", "מִפִּיכֶם.", "אָמַר", "רִבִּי", "אֲבוּנָא.", "וְאִין", "כֵּינִי", "אֲפִילוּ", "בְדִיּנֵי", "נְפָשׁוֹת.", "בַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד", "בָּא", "עָלֶיהָ", "הֲרֵי", "זֶה", "בִסְקִילָה.", "נִמְלְכוּ", "בֵית", "דִּין", "לְעַבְּרוֹ", "וּבָא", "עָלֶיהָ", "אֵינוֹ", "בִסְקִילָה.", "אָמַר", "רִבִּי", "אָבִין.", "אֶקְרָא", "לֵאלֹהִים", "עֶלְיוֹן", "לָאֵל", "גּוֹמֵר", "עָלָי.", "בַּת", "שָׁלֹשׁ", "שָׁנִים", "וְיוֹם", "אֶחָד", "נִמְלְכוּ", "בֵית", "דִּין", "לְעַבְּרוֹ", "אֵין", "הַבְּתוּלִין", "חוֹזְרִין.", "וְאִם", "לָאו", "הַבְּתוּלִין", "חוֹזְרִין."]
def paragraph37 : List String := ["תַּנֵּי", "הַסְּמִיכוֹת", "בִּשְׁלֹשָׁה.", "לֹא", "סְמִיכָה", "הִיא", "סְמִיכוֹת.", "תַּמָּן", "קְרֵיי", "לִמְנוּיָיה", "סְמִיכוּתָא."]
def paragraph38 : List String := ["אָמַר", "רִבִּי", "בָּא.", "בָּרִאשׁוֹנָה", "הָיָה", "כָל", "אֶחָד", "וְאֶחָד", "מְמַנֶּה", "אֶת", "תַּלְמִידָיו.", "כְּגוֹן", "רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי", "מִינָּה", "אֶת", "רִבִּי", "לִיעֶזֶר", "וְאֶת", "רִבִּי", "יְהוֹשֻׁעַ.", "וְרִבִּי", "יְהוֹשֻׁעַ", "אֶת", "רִבִּי", "עֲקִיבָה.", "וְרִבִּי", "עֲקִיבָה", "אֶת", "רִבִּי", "מֵאִיר", "וְאֶת", "רִבִּי", "שִׁמְעוֹן.", "אָמַר.", "יֵשֵׁב", "רִבִּי", "מֵאִיר", "תְּחִילָּה.", "נִתְכַּרְכְּמוּ", "פְנֵי", "רִבִּי", "שִׁמְעוֹן.", "אָמַר", "לוֹ", "רִבִּי", "עֲקִיבָה.", "דַּיֶיךָ", "שֶׁאֲנִי", "וּבוֹרְאֲךָ", "מַכִּירִין", "כּוֹחֲךָ.", "חָזְרוּ", "וְחָלְקוּ", "כָבוֹד", "לַבַּיִת", "הַזֶּה.", "אָמְרוּ.", "בֵּית", "דִּין", "שֶׁמִּינֶּה", "שֶׁלֹּא", "לְדַעַת", "הַנָּשִׂיא", "אֵין", "מִינּוּיוֹ", "מִינּוּי", "וְנָשִׂיא", "שֶׁמִּינֶּה", "שֶׁלֹּא", "לְדַעַת", "בֵּית", "דִּין", "מִינּוּיוֹ", "מִינּוּי.", "חָזְרוּ", "וְהִתְקִינוּ", "שֶׁלֹּא", "יְהוּ", "בֵית", "דֵּין", "מְמַנִּין", "אֶלָּא", "מִדַּעַת", "הַנָּשִׂיא", "וְשֶׁלֹּא", "יְהֵא", "הַנָּשִׂיא", "מְמַנֶּה", "אֶלָּא", "מִדַּעַת", "בֵּית", "דִּין."]
def paragraph42 : List String := ["רִבִּי", "זֵירָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "אִמִּי.", "נִבְדַּק", "אוֹתוֹ", "הָאִישׁ", "וְאָמַר.", "לֹא", "נִתְכַּוַונְתִּי.", "אָמַר", "לֵיהּ.", "לְכִי", "בָדַק."]
def paragraph45 : List String := ["תַּנֵּי.", "הָעֲבָדִים", "וְהַשְּׁטָרוֹת", "וְהַמִּטַּלְטְלִין", "אֵין", "לָהֶן", "אִיגֶּרֶת", "בִּקּוֹרֶת.", "רִבִּי", "יוּדָן", "בֶּן", "פָּזִי", "אָמַר.", "אַכְרָזָה.", "עוּלָּא", "בַר", "יִשְׁמָעֵאל", "אָמַר.", "עֲבָדִים", "שֶׁלֹּא", "יִבְרְחוּ.", "הַשְּׁטָרוֹת", "וְהַמִּטַּלְטְלִין", "שֶׁלֹּא", "יִגָּנֵבוּ.", "רִבִּי", "בָּא", "בַר", "כַּהֲנָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי.", "לֵית", "הָדָא", "אָמְרָה", "שֶׁעֲבָדִים", "נִפְדִּין", "בִּשְׁלֹשָׁה.", "אָמַר", "לֵיהּ.", "אִין.", "וְהָתַנִּינָן", "בַּקַּרְקָעוֹת", "תִּשְׁעָה", "וְכֹהֵן", "וְאָדָם", "כַּיּוֹצֵא", "בָהֶן.", "אָמַר", "לֵיהּ.", "אָכֵין.", "אָדָם", "דָּכָא", "בֶּן", "חוֹרִין", "הוּא.", "חֲנַנְיָה", "בַר", "שֶׁלֶמְיָה", "אָמַר", "בְּשֵׁם", "רַב.", "אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי", "וּבְעָא", "לְמֵיעֲבַד", "כְּרַבָּנִן.", "אֲמַר", "לֵיהּ", "רִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא", "בֶּן", "בֶּן", "רִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא.", "רִבִּי.", "לֹא", "כֵן", "לִימַדְתָּנוּ", "מִשּׁוּם", "זְקֵינֶיךָ.", "אֶלָּא", "אִם", "עָשׂוּ", "אִיגֶּרֶת", "בִּיקּוֹרֶת.", "אֲמַר", "לֵיהּ.", "אִין.", "וַחֲזַר", "וַעֲבַד", "כְּרַבָּן", "גַּמְלִיאֵל."]
def context1s2p41 : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן", "הֶקְדֵּשׁ", "שֶׁפְּדָייוֹ", "יוֹתֵר", "עַל", "דָּמָיו", "הֲרֵי", "זֶה", "פָדוּי.", "וּמַעֲשֵׂר", "שֵׁינִי", "שֶׁפְּדָייוֹ", "יוֹתֵר", "עַל", "דָּמָיו", "הֲרֵי", "זֶה", "אֵינוֹ", "פָדוּי.", "מַה", "בֵין", "הֶקְדֵּשׁ", "מַה", "בֵין", "מַעֲשֵׂר", "שֵׁינִי.", "אָמַר", "רִבִּי", "לָא.", "הֶקְדֵּשׁ", "יֵשׁ", "לוֹ", "תוֹבְעִין", "מַעֲשֵׂר", "שֵׁינִי", "אֵין", "לוֹ", "תוֹבְעִין.", "רִבִּי", "יוֹנָה", "בְעָא.", "כְּמָאן", "דָּמַר.", "אֵינוֹ", "כִנְכָסָיו.", "בְּרַם", "כְּמָאן", "דָּמַר.", "כִנְכָסָיו", "הוּא.", "מַה", "בֵין", "הֶקְדֵּשׁ", "מַה", "בֵין", "מַעֲשֵׂר", "שֵׁינִי.", "אָמַר", "רִבִּי", "יוֹסֵי.", "וְלֹא", "כְבָר", "נֶאֱמַר", "טַעֲמָא.", "הֶקְדֵּשׁ", "יֵשׁ", "לוֹ", "תוֹבְעִין", "מַעֲשֵׂר", "שֵׁינִי", "אֵין", "לוֹ", "תוֹבְעִין."]
def context1s2p23 : List String := ["אֵין", "מְעַבְּרִין", "לֹא", "בַשְּׁבִיעִית", "וְלֹא", "בְמוֹצָאֵי", "שְׁבִיעִית.", "וְאִם", "עִיבְּרוּהָ", "הֲרֵי", "זוֹ", "מְעוּבֶּרֶת.", "אֵימָתַי", "רְגִילִין", "לְעַבֵּר.", "בְּעַרְבֵי", "שְׁבִיעִיּוֹת.", "רִבִּי", "זְעִירָא", "בְשֵׁם", "רִבִּי", "אַבָּהוּ.", "הָדָא", "דְתֵימַר", "עַד", "שֶׁלֹּא", "הִתִּיר", "רִבִּי", "לִיקַּח", "יָרָק", "מֵחוּץ", "לָאָרֶץ", "לָאָרֶץ.", "אֲבָל", "מִשֶּׁהִתִּיר", "רִבִּי", "לִיקַּח", "יָרָק", "מִחוּצָה", "לָאָרֶץ", "לָאָרֶץ", "הִיא", "שְׁבִיעִית", "הִיא", "שְׁאָר", "שְׁנֵי", "שָׁבוּעַ."]
def words : List String := paragraph15 ++ paragraph16 ++ paragraph22 ++ paragraph24 ++ paragraph35 ++ paragraph37 ++ paragraph38 ++ paragraph42 ++ paragraph45

set_option maxHeartbeats 1400000
def complies (earth seen heaven : Bool) := !(earth && seen) || heaven
def meetingPlace (houses fields : Bool) := (houses, fields)
abbrev durationOK (months : Nat) := ¬ (months < 1 ∨ months > 1)
def intercalate (need famine : Bool) := need && !famine
abbrev reaches (day bound extra : Nat) := bound + extra ≤ day
def older (court headApproved : Bool) := !court || headApproved
def bothAssent (otherApproved : Bool) := otherApproved
def reviewed (asked denies : Bool) := asked && denies
def number (free : Bool) := if free then 9 + 1 else 3
def tender (advertised exempt : Bool) := advertised && !exempt

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abba-b-zavida» then decide ((words.drop 0).take 4 = ["רִבִּי", "בָּא", "בַּר", "זַבְדָּא"]) else
  if p = «rav» then decide ((words.drop 4).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «elazar-ben-tzadok-unspecified» then decide ((words.drop 7).take 4 = ["דְּרִבִּי", "לָעְזָר", "בֵּירִבִּי", "צָדוֹק"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 25).take 3 = ["רִבִּי", "לָעְזָר", "בְּשֵׁם"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 28).take 2 = ["רִבִּי", "חֲנִינָה."]) else
  if p = «rabbi-simon» then decide ((words.drop 61).take 2 = ["רִבִּי", "סִימוֹן."]) else
  if p = «rabbi-yirmeyah» then decide ((words.drop 103).take 2 = ["רִבִּי", "יִרְמְיָה"]) else
  if p = «rav-zera» then decide ((words.drop 106).take 3 = ["קוֹמֵי", "רִבִּי", "זְעִירָא."]) else
  if p = «rav-aha» then decide ((words.drop 131).take 2 = ["רִבִּי", "אָחָא"]) else
  if p = «rabbi-yehudah-b-pazi» then decide ((words.drop 133).take 4 = ["וְרִבִּי", "יוּדָה", "בֶּן", "פָּזִי."]) else
  if p = «rabbi-meir» then decide ((words.drop 157).take 4 = ["הָיָה", "רִבִּי", "מֵאִיר", "אוֹמֵר."]) else
  if p = «elisha» then decide ((words.drop 184).take 2 = ["עִיבְּרָהּ", "אֱלִישָׁע."]) else
  if p = «rabbi-oshaya» then decide ((words.drop 194).take 2 = ["רִבִּי", "הוֹשַׁעְיָה"]) else
  if p = «rebbi-abuna» then decide ((words.drop 216).take 3 = ["אָמַר", "רִבִּי", "אֲבוּנָא."]) else
  if p = «rabbi-avin-unspecified» then decide ((words.drop 242).take 3 = ["אָמַר", "רִבִּי", "אָבִין."]) else
  if p = «rabbi-abba» then decide ((words.drop 278).take 3 = ["אָמַר", "רִבִּי", "בָּא."]) else
  if p = «rabban-yochanan-b-zakkai» then decide ((words.drop 290).take 4 = ["רַבָּן", "יוֹחָנָן", "בֶּן", "זַכַּיי"]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 295).take 3 = ["אֶת", "רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 298).take 3 = ["וְאֶת", "רִבִּי", "יְהוֹשֻׁעַ."]) else
  if p = «rabbi-akiva» then decide ((words.drop 303).take 3 = ["אֶת", "רִבִּי", "עֲקִיבָה."]) else
  if p = «shimon-bar-yochai» then decide ((words.drop 311).take 3 = ["וְאֶת", "רִבִּי", "שִׁמְעוֹן."]) else
  if p = «rabbi-ammi» then decide ((words.drop 376).take 3 = ["קוֹמֵי", "רִבִּי", "אִמִּי."]) else
  if p = «ulla-bar-yishmael» then decide ((words.drop 403).take 3 = ["עוּלָּא", "בַר", "יִשְׁמָעֵאל"]) else
  if p = «rebbi-abba-b-kahana» then decide ((words.drop 414).take 4 = ["רִבִּי", "בָּא", "בַר", "כַּהֲנָא"]) else
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 419).take 3 = ["קוֹמֵי", "רִבִּי", "יוֹסֵי."]) else
  if p = «rav-chananiyah-b-shelemya» then decide ((words.drop 446).take 3 = ["חֲנַנְיָה", "בַר", "שֶׁלֶמְיָה"]) else
  if p = «rabi» then decide ((words.drop 452).take 4 = ["אֲתַא", "עוֹבְדָא", "קוֹמֵי", "רִבִּי"]) else
  if p = «rabbi-elazar-b-parta-grandson» then decide ((words.drop 461).take 6 = ["רִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא", "בֶּן", "בֶּן"]) else
  if p = «rabbi-elazar-b-parta» then decide ((words.drop 467).take 4 = ["רִבִּי", "לָעְזָר", "בֶּן", "פְּרָטָא."]) else
  if p = «rabban-gamliel» then decide ((words.drop 487).take 2 = ["כְּרַבָּן", "גַּמְלִיאֵל."]) else
  if p = «rabbi-ila-jerusalem» then decide ((context1s2p41.drop 28).take 3 = ["אָמַר", "רִבִּי", "לָא."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context1s2p41.drop 0).take 3 = ["אָמַר", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem observation (e s h : Bool) :
    (inPassage «rebbi-abba-b-zavida» = true ∧
     inPassage «rav» = true ∧
     inPassage «elazar-ben-tzadok-unspecified» = true ∧
     (words.drop 11).take 14 = ["בְּשָׁעָה", "שֶׁרוֹאִין", "בֵּית", "דִּין", "שֶׁלְּמַעֲלָן", "בֵּית", "דִּין", "שֶׁלְּמַטָּן", "שֶׁמְקַדְּשִׁין", "אוֹתוֹ", "גַּם", "הֵם", "מְקַדְּשִׁין", "אוֹתוֹ."]) ∧
    ((complies e s h = false ↔ e = true ∧ s = true ∧ h = false) ∧ complies false s true = true) := by
  refine ⟨by decide, ?_⟩
  cases e <;> cases s <;> cases h <;> decide

theorem dividedTown (t : Bool) :
    (inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-simon» = true ∧
     inPassage «rabbi-yirmeyah» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-aha» = true ∧
     inPassage «rabbi-yehudah-b-pazi» = true ∧
     (words.drop 48).take 6 = ["מֵאוֹתָהּ", "שָָָׁעָה", "עַקְּרוּהָ", "מִיהוּדָה", "וּקְבָעוּהָ", "בַגָּלִיל."] ∧
     (words.drop 63).take 6 = ["אֵין", "אָנוּ", "מַנִּיחִין", "בִּיהוּדָה", "אֲפִילוּ", "זֶכֶר."] ∧
     (words.drop 99).take 4 = ["בָּתִּים", "מֵיְּהוּדָה", "וְשָׂדוֹת", "מִדָּן."] ∧
     (words.drop 109).take 4 = ["וְלוֹד", "לָאו", "מִיְּהוּדָה", "הִיא."] ∧
     (words.drop 139).take 4 = ["אִיטָה", "עֲבַדְתָּנִי", "מְבַזֶּה", "רַבָּנִן."]) ∧
    (meetingPlace true false = (true,false) ∧ meetingPlace t t ≠ (true,false)) := by
  refine ⟨by decide, ?_⟩
  cases t <;> decide

theorem amountAndTiming (m : Nat) :
    ((context1s2p23.drop 7).take 5 = ["וְאִם", "עִיבְּרוּהָ", "הֲרֵי", "זוֹ", "מְעוּבֶּרֶת."] ∧
     (words.drop 143).take 10 = ["אֵין", "מְעַבְּרִין", "לַשָּׁנָה", "לֹא", "פָחוּת", "מֵחוֹדֶשׁ", "וְלֹא", "יוֹתֵר", "עַל", "חוֹדֶשׁ."] ∧
     (words.drop 153).take 4 = ["וְאִם", "עִיבְּרוּהָ", "אֵינָהּ", "מְעוּבֶּרֶת."]) ∧
    ((durationOK m ↔ m = 1) ∧ ¬durationOK (m + 2)) := by
  refine ⟨by decide, ?_⟩
  unfold durationOK
  omega

theorem famine (n f : Bool) :
    (inPassage «rabbi-meir» = true ∧
     inPassage «elisha» = true ∧
     (words.drop 176).take 10 = ["וְהוֹאִיל", "וְהָיְתָה", "הַשָּׁנָה", "צְרִיכָה", "לְהִתְעַבֵּר", "מִפְּנֵי", "מַה", "לֹא", "עִיבְּרָהּ", "אֱלִישָׁע."] ∧
     (words.drop 188).take 6 = ["שֶׁהָיוּ", "שְׁנֵי", "רְעָבוֹן", "וְהָיוּ", "קוֹפְצִים", "לַגְּרָנוֹת."]) ∧
    (intercalate n f ≠ n ↔ n = true ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases n <;> cases f <;> decide

theorem postponedBoundary (d a x : Nat) :
    (inPassage «rabbi-oshaya» = true ∧
     inPassage «rebbi-abuna» = true ∧
     inPassage «rabbi-avin-unspecified» = true ∧
     (words.drop 211).take 5 = ["כַּמָּה", "שְׂכַר", "בָּתִּים", "יוֹצֵא", "מִפִּיכֶם."] ∧
     (words.drop 234).take 8 = ["נִמְלְכוּ", "בֵית", "דִּין", "לְעַבְּרוֹ", "וּבָא", "עָלֶיהָ", "אֵינוֹ", "בִסְקִילָה."] ∧
     (words.drop 242).take 3 = ["אָמַר", "רִבִּי", "אָבִין."] ∧
     (words.drop 256).take 7 = ["נִמְלְכוּ", "בֵית", "דִּין", "לְעַבְּרוֹ", "אֵין", "הַבְּתוּלִין", "חוֹזְרִין."]) ∧
    ((reaches d a 0 ∧ ¬reaches d a x) ↔ a ≤ d ∧ d < a + x) := by
  refine ⟨by decide, ?_⟩
  unfold reaches
  omega

theorem threeForAppointment (n j : Nat) :
    ((words.drop 267).take 3 = ["תַּנֵּי", "הַסְּמִיכוֹת", "בִּשְׁלֹשָׁה."] ∧
     (words.drop 274).take 4 = ["תַּמָּן", "קְרֵיי", "לִמְנוּיָיה", "סְמִיכוּתָא."]) ∧
    (3 * n ≤ j → (j + 1 ≥ 3 * (n + 1) ∧ j < 3 * (n + 1) ↔ j = 3 * n + 2)) := by
  refine ⟨by decide, ?_⟩
  omega

theorem stagesOfConsent (c a : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rabban-yochanan-b-zakkai» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-akiva» = true ∧
     inPassage «rabbi-meir» = true ∧
     inPassage «shimon-bar-yochai» = true ∧
     (words.drop 281).take 8 = ["בָּרִאשׁוֹנָה", "הָיָה", "כָל", "אֶחָד", "וְאֶחָד", "מְמַנֶּה", "אֶת", "תַּלְמִידָיו."] ∧
     (words.drop 294).take 7 = ["מִינָּה", "אֶת", "רִבִּי", "לִיעֶזֶר", "וְאֶת", "רִבִּי", "יְהוֹשֻׁעַ."] ∧
     (words.drop 301).take 13 = ["וְרִבִּי", "יְהוֹשֻׁעַ", "אֶת", "רִבִּי", "עֲקִיבָה.", "וְרִבִּי", "עֲקִיבָה", "אֶת", "רִבִּי", "מֵאִיר", "וְאֶת", "רִבִּי", "שִׁמְעוֹן."] ∧
     (words.drop 347).take 8 = ["וְנָשִׂיא", "שֶׁמִּינֶּה", "שֶׁלֹּא", "לְדַעַת", "בֵּית", "דִּין", "מִינּוּיוֹ", "מִינּוּי."] ∧
     (words.drop 365).take 8 = ["וְשֶׁלֹּא", "יְהֵא", "הַנָּשִׂיא", "מְמַנֶּה", "אֶלָּא", "מִדַּעַת", "בֵּית", "דִּין."]) ∧
    (older c a ≠ bothAssent a ↔ c = false ∧ a = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases a <;> decide

theorem deferredExamination (a d : Bool) :
    (inPassage «rav-zera» = true ∧
     inPassage «rabbi-ammi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-ila-jerusalem» = true ∧
     (context1s2p41.drop 3).take 8 = ["הֶקְדֵּשׁ", "שֶׁפְּדָייוֹ", "יוֹתֵר", "עַל", "דָּמָיו", "הֲרֵי", "זֶה", "פָדוּי."] ∧
     (words.drop 379).take 6 = ["נִבְדַּק", "אוֹתוֹ", "הָאִישׁ", "וְאָמַר.", "לֹא", "נִתְכַּוַונְתִּי."] ∧
     (words.drop 387).take 2 = ["לְכִי", "בָדַק."]) ∧
    (reviewed a d ≠ d ↔ a = false ∧ d = true) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> decide

theorem noticeAndValuation (ad exempt : Bool) :
    (inPassage «rabbi-yehudah-b-pazi» = true ∧
     inPassage «ulla-bar-yishmael» = true ∧
     inPassage «rebbi-abba-b-kahana» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     inPassage «rav-chananiyah-b-shelemya» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-elazar-b-parta-grandson» = true ∧
     inPassage «rabbi-elazar-b-parta» = true ∧
     inPassage «rabban-gamliel» = true ∧
     (words.drop 390).take 7 = ["הָעֲבָדִים", "וְהַשְּׁטָרוֹת", "וְהַמִּטַּלְטְלִין", "אֵין", "לָהֶן", "אִיגֶּרֶת", "בִּקּוֹרֶת."] ∧
     (words.drop 407).take 7 = ["עֲבָדִים", "שֶׁלֹּא", "יִבְרְחוּ.", "הַשְּׁטָרוֹת", "וְהַמִּטַּלְטְלִין", "שֶׁלֹּא", "יִגָּנֵבוּ."] ∧
     (words.drop 425).take 3 = ["שֶׁעֲבָדִים", "נִפְדִּין", "בִּשְׁלֹשָׁה."] ∧
     (words.drop 432).take 6 = ["בַּקַּרְקָעוֹת", "תִּשְׁעָה", "וְכֹהֵן", "וְאָדָם", "כַּיּוֹצֵא", "בָהֶן."] ∧
     (words.drop 441).take 5 = ["אָדָם", "דָּכָא", "בֶּן", "חוֹרִין", "הוּא."] ∧
     (words.drop 477).take 5 = ["אֶלָּא", "אִם", "עָשׂוּ", "אִיגֶּרֶת", "בִּיקּוֹרֶת."] ∧
     (words.drop 485).take 4 = ["וַחֲזַר", "וַעֲבַד", "כְּרַבָּן", "גַּמְלִיאֵל."]) ∧
    (number true = number false + 7 ∧ (tender ad exempt ≠ ad ↔ ad = true ∧ exempt = true)) := by
  refine ⟨by decide, ?_⟩
  cases ad <;> cases exempt <;> decide

end Talmud.CalendarConsentAndJudicialPanels
