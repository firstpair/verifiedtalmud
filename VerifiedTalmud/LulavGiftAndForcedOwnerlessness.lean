import VerifiedTalmud.Catalog
/-! 4:2:1–2. The elders teach everyone to give the lulav as a gift to whoever receives it. The second flag marks a declaration imposed on the owner. There the owner renounces by his own decision, so without his will nothing takes effect; here it is imposed on him. Rabbi Lazar is taken as Rabbi Elazar ben Pedat and Rabbi Dosa as the tanna. -/
namespace Talmud.LulavGiftAndForcedOwnerlessness
open Catalog

def paragraph1 : List String := ["משנה:", "מִצְוַת", "לוּלָב", "כֵּיצַד.", "כָּל", "הָעָם", "מוֹלִיכִין", "אֶת", "לוּלְבֵיהֶן", "לְהַר", "הַבָּיִת", "וְהַחַזָּנִין", "מְקַבְּלִין", "מִיָּדָן", "וְסוֹדְרִין", "אוֹתָן", "עַל", "גַּג", "הָאִצְטְבָה", "וְהַזְּקֵנִים", "מַנִּיחִין", "אֶת", "שֶׁלָּהֶן", "בַּלִּשְׁכָּה", "וּמְלַמְּדִין", "אוֹתָן", "לוֹמַר", "כָּל", "מִי", "שֶׁמַּגִּיעַ", "לוּלָבִי", "בְיָדוֹ", "הֲרֵי", "הוּא", "לוֹ", "מַתָּנָה.", "מַשְׁכִּימִין", "וּבָאִין", "הַחַזָּנִין", "מְזָרְקִין", "לִפְנֵיהֶן", "וְהֵן", "מְחַטְּפִין", "וּמַכִּין", "אִישׁ", "אֶת", "חֲבֵירוֹ.", "וּכְשֶׁרָאוּ", "בֵית", "דִּין", "שֶׁהָיוּ", "בָאִין", "לִידֵי", "סַכָּנָה", "הִתְקִינוּ", "שֶׁיְּהֵא", "כָל", "אֶחָד", "וְאֶחָד", "נוֹטֵל", "בְּבֵיתוֹ:"]
def paragraph2 : List String := ["הלכה:", "רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָיא", "בָעֵי.", "מַתְנִיתָא", "דְלֹא", "כְרִבִּי", "דוֹסָא.", "דְּרִבִּי", "דוֹסָא", "אָמַר.", "בְּשַׁחֲרִית", "אָדָם", "צָרִיךְ", "לוֹמַר.", "כָּל", "מַה", "שֶׁיְּלַקְּטוּ", "הָעֲנִיִים", "הַיּוֹם", "מִבֵּין", "הַעֳמָרִים", "הֶבְקֵר", "הֲרֵי", "הוּא", "הֶבְקֵר.", "רִבִּי", "יוּדָה", "אוֹמֵר.", "לְעִיתּוֹתֵי", "עֶרֶב.", "וַחֲכָמִים", "אוֹמְרִים.", "אֵין", "הֶבְקֵר", "אַנָּסִים", "הֶבְקֵר.", "שֶׁאֵין", "אָנוּ", "אַחְרָאִין", "לָרַמָּאִים.", "תַּמָּן", "אַתְּ", "אָמַר.", "אֵין", "הֶבְקֵר", "אַנָּסִים", "הֶבְקֵר.", "וְהָכָא", "אַתְּ", "אָמַר.", "הֶבְקֵר", "אַנָּסִים", "הֶבְקֵר.", "אָמַר", "רִבִּי", "לָעְזָר.", "תַּמָּן", "עַל", "דַּעְתּוֹ", "הוּא", "מַבְקִר.", "בְּרַם", "הָכָא", "עַל", "כָּרְחוֹ", "הוּא", "מַבְקִר.", "אָמַר", "רִבִּי", "חֲנַנְיָה", "בְּרֵיהּ", "דְּרִבִּי", "הִילֵּל.", "וְיֵאוּת.", "תֵּדָע", "לָךְ", "שֶׁהוּא", "כֵן.", "שֶׁכְּבָר", "חִילּוּפָיו", "בְיָדוֹ."]

def words : List String := paragraph1 ++ paragraph2
abbrev renunciationValid (willing imposed : Bool) := willing || imposed

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jacob-the-southerner» then decide ((words.drop 62).take 3 = ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָיא"]) else
  if p = «rabbi-dosa» then decide ((words.drop 68).take 2 = ["כְרִבִּי", "דוֹסָא."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 88).take 3 = ["רִבִּי", "יוּדָה", "אוֹמֵר."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 116).take 3 = ["אָמַר", "רִבִּי", "לָעְזָר."]) else
  if p = «rebbi-hananiah-b-rebbi-hillel» then decide ((words.drop 131).take 5 = ["רִבִּי", "חֲנַנְיָה", "בְּרֵיהּ", "דְּרִבִּי", "הִילֵּל."]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rebbi-jacob-the-southerner» = true ∧
     inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-hananiah-b-rebbi-hillel» = true ∧
     (words.drop 27).take 9 = ["כָּל", "מִי", "שֶׁמַּגִּיעַ", "לוּלָבִי", "בְיָדוֹ", "הֲרֵי", "הוּא", "לוֹ", "מַתָּנָה."]) ∧
    (renunciationValid w true = true) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (i : Bool) :
    (inPassage «rebbi-jacob-the-southerner» = true ∧
     inPassage «rabbi-dosa» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rebbi-hananiah-b-rebbi-hillel» = true ∧
     (words.drop 119).take 11 = ["תַּמָּן", "עַל", "דַּעְתּוֹ", "הוּא", "מַבְקִר.", "בְּרַם", "הָכָא", "עַל", "כָּרְחוֹ", "הוּא", "מַבְקִר."]) ∧
    (renunciationValid false i = true ↔ i = true) := by
  refine ⟨by decide, ?_⟩
  cases i <;> decide

end Talmud.LulavGiftAndForcedOwnerlessness
