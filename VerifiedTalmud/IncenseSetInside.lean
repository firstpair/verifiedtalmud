import VerifiedTalmud.Catalog
/-! 1:5:6–7. The first flag marks presence in the Tent and the second an entry made in the proper manner. The verse places the incense on the fire inside, before the Lord. Preparing it outside and carrying it in is rejected. -/
namespace Talmud.IncenseSetInside
open Catalog

def paragraph6 : List String := ["בָּעוּן", "קוֹמֵי", "רִבִּי", "אַבָּהוּ.", "וְהָא", "כְתִיב.", "וְכָל", "אָדָם", "לֹא", "יִהְיֶה", "בְּאֹהֶל", "מוֹעֵד", "בְּבוֹאוֹ", "לְכַפֵּר", "בַּקּוֹדֶשׁ", "עַד", "צֵאתוֹ.", "אֲפִילוּ", "אוֹתָן", "שֶׁכָּתוּב", "בָּהֶן", "וּדְמוּת", "פְּנֵיהֶם", "פְּנֵי", "אָדָם", "לֹא", "יִהְיוּ", "בְּאֹהֶל", "מוֹעֵד.", "אָמַר", "לוֹן.", "בְּשָׁעָה", "שָׁהוּא", "נִכְנַס", "כְּדַרְכּוֹ."]
def paragraph7 : List String := ["כָּתוּב", "וְהֵבִיא", "מִבֵּית", "לַפָּרֹכֶת.", "וְנָתַן", "אֶת", "הַקְּטוֹרֶת", "עַל", "הָאֵשׁ", "לִפְנֵי", "יְי.", "שֶׁלֹּא", "יְתַקֵּן", "מִבַּחוּץ", "וְיַכְנִיס", "מִבִּפְנִים.", "שֶׁהֲרֵי", "הַצְּדוּקִין", "אוֹמְרִין.", "יְתַקֵּן", "מִבַּחוּץ", "וְיַכְנִיס.", "אִם", "לִפְנֵי", "בָשָׂר", "וָדָם", "עוֹשִׂין", "כֵּן", "קַל", "וָחוֹמֶר", "לִפְנֵי", "הַמָּקוֹם.", "וְאוֹמֵר", "כִּי", "בֶּעָנָן", "אֵרָאֶה", "עַל", "הַכַּפּוֹרֶת.", "אָמְרוּ", "לָהֶן", "חֲכָמִים.", "וַהֲלֹא", "כְּבָר", "נֶאֱמַר", "וְנָתַן", "אֶת", "הַקְּטוֹרֶת", "עַל", "הָאֵשׁ", "לִפְנֵי", "יְי.", "אֵינֹו", "נוֹתֵן", "אֶלָּא", "מִבִּפְנִים.", "[אִם", "כֵּן", "לָמָּה", "נֶאֱמַר", "כִּי", "בֶּעָנָן", "אֵרָאֶה", "עַל", "הַכַּפּוֹרֶת.]", "מְלַמֵּד", "שֶׁהוּא", "נוֹתֵן", "בָהּ", "מַעֲלֶה", "עָשָׁן.", "וּמְנַיִין", "שֶׁהוּא", "נוֹתֵן", "בָהּ", "מַעֲלֶה", "עָשָׁן.", "תַּלְמוּד", "לוֹמַר", "וְכִסָּה", "עֲנַן", "הַקְּטוֹרֶת", "[אֶת", "הַכַּפּוֹרֶת", "אֲשֶׁר", "עַל", "הָאָרוֹן", "וְלֹא", "יָמוּת].", "הָא", "אִם", "לֹא", "נָתַן", "בָהּ", "מַעֲלֶה", "עָשָׁן", "אוֹ", "שֶׁחִיסֵּר", "אַחַת", "מִסַּמְמָנֶיהָ", "חַיָיב", "מִיתָה.", "וְלֹא", "יָמוּת", "הֲרֵי", "זֶה", "עוֹנֶשׁ.", "כִּי", "בֶּעָנָן", "אֵרָאֶה", "עַל", "הַכַּפּוֹרֶת.", "הֲרֵי", "זֶה", "אַזְהָרָה."]

def words : List String := paragraph6 ++ paragraph7
abbrev barred (inTent properEntry : Bool) := inTent && properEntry
abbrev valid (preparedOutside placedInside : Bool) := !preparedOutside && placedInside

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abahu» then decide ((words.drop 2).take 2 = ["רִבִּי", "אַבָּהוּ."]) else
  false

theorem textualCase (t e : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 31).take 4 = ["בְּשָׁעָה", "שָׁהוּא", "נִכְנַס", "כְּדַרְכּוֹ."]) ∧
    (barred t e = true ↔ t = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases e <;> decide

theorem consequence (o i : Bool) :
    (inPassage «rabbi-abahu» = true ∧
     (words.drop 46).take 5 = ["שֶׁלֹּא", "יְתַקֵּן", "מִבַּחוּץ", "וְיַכְנִיס", "מִבִּפְנִים."]) ∧
    (valid o i = true ↔ o = false ∧ i = true) := by
  refine ⟨by decide, ?_⟩
  cases o <;> cases i <;> decide

end Talmud.IncenseSetInside
