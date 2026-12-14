import VerifiedTalmud.Catalog
/-! 7:2:35. The flags mark following Ḥizqiah and selecting all of one kind. Ḥizqiah holds him liable; for Rebbi Joḥanan he is liable only in the case the baraita singles out, selecting all of the kind. The flags mark taking the food out of the refuse and eating it at once. Rebbi Immi had his guests take the lupines and beans to eat, leaving the chips behind. -/
namespace Talmud.SelectingFoodFromFood
open Catalog

def words : List String := ["בִּירֵר", "אוֹכְלִים", "מִתּוֹךְ", "אוֹכְלִים.", "חִזְקִיָּה", "אָמַר.", "חַיָיב.", "רִבִּי", "יוֹחָנָן", "אָמַר.", "פָּטוּר.", "מַתְנִיתָא", "פְלִיגָה", "עַל", "חִזְקִיָּה.", "דְּאָמַר.", "בּוֹרֵר", "וְאוֹכֵל", "בּוֹרֵר", "וּמַנִּיחַ", "עַל", "הַשּׁוּלְחָן.", "רִבִּי", "בּוּן", "בַּר", "חִיָיה", "בְשֵׁם", "רִבִּי", "שְׁמוּאֵל", "בַּר", "רַב", "יִצְחָק.", "תִּיפְתָּר", "שֶׁהָיוּ", "אוֹרְחִין", "אוֹכְלִין", "רִאשׁוֹנָה", "רִאשׁוֹנָה.", "וְהָתַנֵּי.", "וּבִלְבַד", "שֶׁלֹּא", "יָבוֹר", "אֶת", "כָּל", "אוֹתוֹ", "הַמִּין.", "אִם", "עָשָׂה", "כֵן", "בַּשַּׁבָּת", "חַיָיב.", "עַל", "דַּעְתֵּיהּ", "דְּחִזְקִיָּה.", "שֶׁכֵּן", "הַבּוֹרֵר", "כְּדַרְכּוֹ", "בַּשַּׁבָּת", "חַיָיב.", "עַל", "דַּעְתֵּיהּ", "דְּרִבִּי", "יוֹחָנָן.", "שֶׁכֵּן", "הַבּוֹרֵר", "כְּדַרְכּוֹ", "בְמָקוֹם", "אֶחָד", "חַיָיב.", "עַל", "דַּעְתֵּיהּ", "דְּחִזְקִיָּה.", "אֲפִילוּ", "עִיגּוּלִין", "מִן", "גַּוְא", "עִיגּוּלִין.", "אֲפִילוּ", "רִימּוֹנִים", "מִן", "גַּוְא", "רִמּוֹנִים.", "אוֹ", "כֵינִי.", "אֲפִילוּ", "בְּנֵי", "נַשׁ", "מִן", "גַּו", "בְּנֵי", "נַשׁ.", "מַיי", "כְדוֹן.", "כָּל", "עַמָּא", "מוֹדֵיי", "לְהָדָא", "דְרִבִּי", "אִימִּי.", "דְרִבִּי", "אִימִּי", "הֲוָה", "לֵיהּ", "אוֹרְחִין.", "אַפִּיק", "קוֹמֵיהוֹן", "תּוּרְמוֹסִין", "וּפַסִילִיָין.", "אֲמַר", "לוֹן.", "הָבוֹן", "דַּעְתֵּיכוֹן", "דַּאֲתוֹן", "מֵיכוֹל", "קִינְסָיָיא", "בְסוֹפָא."]

abbrev liable (followsHizkiyah selectedAllOfKind : Bool) : Bool := followsHizkiyah || selectedAllOfKind
abbrev agreedPermitted (takesFood eatsNow : Bool) : Bool := takesFood && eatsNow

def inPassage (p : Person) : Bool :=
  if p = «hizkiyah-b-hiyya» then decide ((words.drop 4).take 3 = ["חִזְקִיָּה", "אָמַר.", "חַיָיב."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 4 = ["רִבִּי", "יוֹחָנָן", "אָמַר.", "פָּטוּר."]) else
  if p = «rebbi-immi» then decide ((words.drop 99).take 3 = ["דְרִבִּי", "אִימִּי", "הֲוָה"]) else
  false

theorem textualCase (a : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-immi» = true ∧
     (words.drop 0).take 7 = ["בִּירֵר", "אוֹכְלִים", "מִתּוֹךְ", "אוֹכְלִים.", "חִזְקִיָּה", "אָמַר.", "חַיָיב."]) ∧
    (liable true a = true ∧ (liable false a = true ↔ a = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

theorem consequence (t e : Bool) :
    (inPassage «hizkiyah-b-hiyya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-immi» = true ∧
     (words.drop 93).take 6 = ["כָּל", "עַמָּא", "מוֹדֵיי", "לְהָדָא", "דְרִבִּי", "אִימִּי."]) ∧
    (agreedPermitted t e = true ↔ t = true ∧ e = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases e <;> decide

end Talmud.SelectingFoodFromFood
