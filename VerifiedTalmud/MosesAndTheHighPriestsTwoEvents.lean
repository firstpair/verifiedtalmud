import VerifiedTalmud.Catalog
/-! 7:1:1–2. The Gemara links the public reading to the command to Moses. Treat the reading and burning as two observations at specified times. When they coincide, a spectator can make both exactly when no travel time is required. If one event is delayed, the exact threshold for seeing both is the travel time in either direction. The limit requires no prohibition on attendance. -/
namespace Talmud.MosesAndTheHighPriestsTwoEvents
open Catalog

def paragraph1 : List String := ["משנה:", "בָּא", "לוֹ", "כֹהֵן", "גָּדוֹל", "לִקְרוֹת.", "אִם", "רוֹצֶה", "לִקְרוֹת", "בְּבִגְדֵי", "בוּץ", "קוֹרֵא", "וְאִם", "לָאו", "בְאִיסְטְלִית", "לָבָן", "מִשֶּׁלּוֹ.", "חַזַּן", "הַכְּנֶסֶת", "נוֹטֵל", "סֵפֶר", "תּוֹרָה", "וְנוֹתְנוֹ", "לְרֹאשׁ", "הַכְּנֶסֶת", "וְרֹאשׁ", "הַכְּנֶסֶת", "נוֹתְנוֹ", "לַסְּגָן", "וְהַסְּגָן", "נוֹתְנוֹ", "לְכֹהֵן", "גָּדוֹל", "וְכֹהֵן", "גָּדוֹל", "עוֹמֵד", "וּמְקַבֵּל", "וְקוֹרֵא", "וְעוֹמֵד", "וְקוֹרֵא", "אַחֲרֵי", "מוֹת", "וְאַךְ", "בֶּעָשׂוֹר", "וְגוֹלֵל", "אֶת", "הַתּוֹרָה", "וּמַנִּיחָהּ", "בְּחֵיקוֹ", "וְאוֹמֵר", "יוֹתֵר", "מִמַּה", "שֶּׁקָּרִיתִי", "לִפְנֵיכֶם", "כָּתוּב", "כָּאן", "וּבֶעָשׂוֹר", "שֶׁבְּחוּמַּשׁ", "הַפְּקוּדִים", "קוֹרֵא", "עַל", "פֶּה", "וּמְבָרֵךְ", "עָלֶיהָ", "שְׁמוֹנֶה", "בְרָכוֹת", "עַל", "הַתּוֹרָה", "וְעַל", "הָעֲבוֹדָה", "וְעַל", "הַהוֹדָיָיה", "וְעַל", "מְחִילַת", "הֶעָוֹן", "וְעַל", "הַמִּקְדָּשׁ", "וְעַל", "יִשְׂרָאֵל", "וְעַל", "הַכֹּהֲנִים", "וְעַל", "שְׁאָר", "הַתְּפִילָּה:", "הָרוֹאֶה", "כֹהֵן", "גָּדוֹל", "שֶׁהוּא", "קוֹרֵא", "אֵינוֹ", "רוֹאֶה", "פַר", "וְשָׂעִיר", "הַנִּשְׂרָפִים", "הָרוֹאֶה", "פַר", "וְשָׂעִיר", "הַנִּשְׂרָפִין", "אֵינוֹ", "רוֹאֶה", "כֹהֵן", "גָּדוֹל", "כְּשֶׁהוּא", "קוֹרֵא.", "לֹא", "מִפְּנֵי", "שֶׁאֵינוֹ", "רַשַּׁאי", "אֶלָּא", "שֶׁהָיְתָה", "דֶרֶךְ", "רְחוֹקָה", "וּמְלֶאכֶת", "שְׁנֵיהֶן", "הָיְתָה", "נַעֲשֵׂית", "כְּאֶחָת:"]
def paragraph2 : List String := ["הלכה:", "בָּא", "לוֹ", "כֹהֵן", "גָּדוֹל", "כול׳.", "מְנַיִין", "לִקְרִיאַת", "הַפָּרָשָׁה.", "רִבִּי", "אִידִי", "בְשֵׁם", "רִבִּי", "יִצְחָק.", "וַיַּעַשׂ", "מַה", "תַלְמוּד", "לוֹמַר", "כַּאֲשֶׁר", "צִוָּה", "יְי", "אֶת", "מֹשֶׁה.", "מִיכָּן", "לִקְרִיאַת", "הַפָּרָשָׁה."]

def words : List String := paragraph1 ++ paragraph2
def canSeeBoth (travel first second : Nat) := first + travel ≤ second ∨ second + travel ≤ first

def inPassage (p : Person) : Bool :=
  if p = «moses» then decide ((words.drop 139).take 1 = ["מֹשֶׁה."]) else
  false

theorem textualCase (d t : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 104).take 8 = ["לֹא", "מִפְּנֵי", "שֶׁאֵינוֹ", "רַשַּׁאי", "אֶלָּא", "שֶׁהָיְתָה", "דֶרֶךְ", "רְחוֹקָה"] ∧
     (words.drop 112).take 5 = ["וּמְלֶאכֶת", "שְׁנֵיהֶן", "הָיְתָה", "נַעֲשֵׂית", "כְּאֶחָת:"] ∧
     (words.drop 135).take 5 = ["כַּאֲשֶׁר", "צִוָּה", "יְי", "אֶת", "מֹשֶׁה."]) ∧
    (canSeeBoth d t t ↔ d = 0) := by
  refine ⟨by decide, ?_⟩
  unfold canSeeBoth
  omega

theorem consequence (d t gap : Nat) :
    (inPassage «moses» = true ∧
     (words.drop 84).take 10 = ["הָרוֹאֶה", "כֹהֵן", "גָּדוֹל", "שֶׁהוּא", "קוֹרֵא", "אֵינוֹ", "רוֹאֶה", "פַר", "וְשָׂעִיר", "הַנִּשְׂרָפִים"] ∧
     (words.drop 94).take 10 = ["הָרוֹאֶה", "פַר", "וְשָׂעִיר", "הַנִּשְׂרָפִין", "אֵינוֹ", "רוֹאֶה", "כֹהֵן", "גָּדוֹל", "כְּשֶׁהוּא", "קוֹרֵא."]) ∧
    ((canSeeBoth d t (t + gap) ↔ d ≤ gap) ∧ (canSeeBoth d (t + gap) t ↔ d ≤ gap)) := by
  refine ⟨by decide, ?_⟩
  unfold canSeeBoth
  omega

end Talmud.MosesAndTheHighPriestsTwoEvents
