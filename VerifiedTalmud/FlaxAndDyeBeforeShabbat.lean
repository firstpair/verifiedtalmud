import VerifiedTalmud.Catalog
/-! 1:6:1. Use readiness for steaming of the flax or uptake of color by wool before nightfall. The House of Shammai requires this lead time, the House of Hillel waives the timing test. In the qualification by Rav Yehuda in Shmuel’s name the vat must be removed from the heat. Hold that independent precaution even where the timing test is waived. -/
namespace Talmud.FlaxAndDyeBeforeShabbat
open Catalog

def words : List String := ["משנה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים", "אֵין", "נוֹתְנִין", "אוּנִין", "שֶׁל", "פִּשְׁתָּן", "לְתוֹךְ", "הַתַּנּוּר", "אֶלָּא", "כְּדֵי", "שֶׁיַּהֲבִילוּ", "מִבְּעוֹד", "יוֹם.", "וְלֹא", "אֶת", "הַצֶּמֶר", "לַיּוֹרָה", "אֶלָּא", "כְדֵי", "שֶׁיִּקְלוֹט", "אֶת", "הָעַיִן.", "וּבֵית", "הִלֵּל", "מַתִּירִין."]

def context1s6p2 : List String := ["הלכה:", "בֵּית", "שַׁמַּאי", "אוֹמְרִים.", "אֵין", "נוֹתְנִין", "אוּנִין", "שֶׁלְּפִּשְׁתָּן", "בְּתוֹךְ", "הַתַּנּוּר", "כול׳.", "מַהוּ", "מִיתְהַנֵּי.", "אָמַר", "רִבִּי", "אַבָּהוּ.", "כְּגוֹן", "אִילֵּין", "קוּרְיָיאֵי", "דְּלַא", "מְקַפְּדִין.", "רַב", "יְהוּדָה", "בְשֵׁם", "שְׁמוּאֵל.", "וְהִיא", "שֶׁתְּהֵא", "הַיּוֹרֶה", "עֲקוּרָה.", "אֲבָל", "אִם", "הָיְתָה", "הַיּוֹרֶה", "קְבוּעָה", "אֲסוּרָה.", "מִפְּנֵי", "שֶׁהוּא", "מִתְיָירֵא", "שֶׁמָּא", "מִתְאַכֵּל", "צִיבְעוּ", "וְהוּא", "מוֹסִיף", "מוֹי.", "רִבִּי", "שְׁמוּאֵל", "בְּשֵׁם", "רִבִּי", "אַבָּהוּ.", "בֵּית", "הִלֵּל", "יָלְפִין", "מְלֶאכֶת", "הֵיתֵר", "מִמְּלֶאכֶת", "אִיסּוּר.", "אִילּוּ", "עָשָׂה", "כֵן", "בַּשַּׁבַּת", "שֶׁמָּא", "אֵינוֹ", "אָסוּר.", "וְדִכְוָותָהּ", "עָשָׂה", "כֵן", "מִבְּעוֹד", "יוֹם", "מוּתָּר."]
def start (hillel ready : Bool) := hillel || ready
def vat (hillel ready removed : Bool) := start hillel ready && removed
def inPassage (p : Person) : Bool :=
  if p = «rav-yehudah-b-yechezkel» then decide ((context1s6p2.drop 21).take 2 = ["רַב", "יְהוּדָה"]) else
  if p = «shmuel-(amora)» then decide ((context1s6p2.drop 23).take 2 = ["בְשֵׁם", "שְׁמוּאֵל."]) else
  false

theorem textualCase (r : Bool) :
    ((words.drop 4).take 12 = ["אֵין", "נוֹתְנִין", "אוּנִין", "שֶׁל", "פִּשְׁתָּן", "לְתוֹךְ", "הַתַּנּוּר", "אֶלָּא", "כְּדֵי", "שֶׁיַּהֲבִילוּ", "מִבְּעוֹד", "יוֹם."] ∧
     (words.drop 16).take 9 = ["וְלֹא", "אֶת", "הַצֶּמֶר", "לַיּוֹרָה", "אֶלָּא", "כְדֵי", "שֶׁיִּקְלוֹט", "אֶת", "הָעַיִן."]) ∧
    (start false r ≠ start true r ↔ r = false) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (r removed : Bool) :
    (inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 25).take 3 = ["וּבֵית", "הִלֵּל", "מַתִּירִין."]) ∧
    (((context1s6p2.drop 25).take 4 = ["וְהִיא", "שֶׁתְּהֵא", "הַיּוֹרֶה", "עֲקוּרָה."]) ∧ (vat true r removed = removed ∧ vat true r false = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases r <;> cases removed <;> decide

end Talmud.FlaxAndDyeBeforeShabbat
