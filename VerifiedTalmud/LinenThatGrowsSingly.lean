import VerifiedTalmud.Catalog
/-! 9:1:5. The flags mark a fibre that grows singly and wool. Bad is linen, which grows one stalk per seed. The tradition of Ezekiel forbids wool on the priests inside the inner gates, so wool never fits the word. -/
namespace Talmud.LinenThatGrowsSingly
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "זְעִירָא", "כְּתִיב", "כְּתוֹנֶת", "בַּד", "קוֹדֶשׁ", "יִלְבָּשׁ", "בַּד", "שֶׁהוּא", "עוֹלֶה", "יְחִידִי.", "וַהֲרֵי", "צֶמֶר", "עוֹלֶה", "יְחִידִי.", "פִּירֵשׁ", "בַּקַּבָּלָה", "וְלֹא", "יַעֲלֶה", "עֲלֵיהֶם", "צֶמֶר", "בְּשָׁרְתָם", "בְּשַׁעֲרֵי", "הַפְּנִימִית", "וּבָיְתָה.", "הָא", "מִבְּחוּץ", "מוּתָּר", "לַעֲלוֹת", "עֲלֵיהֶם.", "מְנַיִין", "שֶׁהֵן", "מוּתָּרִין", "בְּכִלְאַיִם", "שֶׁנֶּאֱמַר", "וְאֶת", "הַמִּצְנֶפֶת", "שֵׁשׁ", "וְאֶת", "פַּאֲרֵי", "הַמִּגְבָּעוֹת", "שֵׁשׁ", "וְאֶת", "מִכְנְסֵי", "הַבַּד", "שֵׁשׁ", "מָשְׁזָר", "וְאֶת", "הָאַבְנֵט", "שֵׁשׁ", "מָשְׁזָר", "תְּכֵלֶת", "וְאַרְגָּמָן", "וְתוֹלַעַת", "שָׁנִי.", "וּכְתִיב", "פַּאֲרֵי", "פִּשְׁתִּים", "יִהְיוּ", "עַל", "רֹאשָׁם", "וּמִכְנְסֵי", "פִשְׁתִּים", "יִהְיוּ", "עַל", "מָתְנֵיהֶם", "וְלֹא", "יַחְגְּרוּ", "בְּיָזַע.", "אַתְּ", "דְּרַשׁ", "שֵׁשׁ", "מִשֵּׁשׁ", "שֵׁשׁ", "מִפַּאֲרֵי", "פַּאֲרֵי", "מִפַּאֲרֵי.", "מַה", "שְׁנִי", "תוֹלַעַת", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "רוּחַ", "חַיִים", "אַף", "כָּל", "דָּבָר", "שֶׁיֵּשׁ", "בּוֹ", "רוּחַ", "חַיִים.", "מַה", "צֶמֶר", "שֶׁאֵין", "לוֹ", "שֵׁם", "לְוַויי", "אוֹף", "פִּשְׁתִּים", "שֶׁאֵין", "לָהּ", "שֵׁם", "לְוַויי."]

abbrev fitsBad (growsSingly isWool : Bool) : Bool := growsSingly && !isWool

def inPassage (p : Person) : Bool :=
  if p = «rav-zera» then decide ((words.drop 0).take 3 = ["אָמַר", "רִבִּי", "זְעִירָא"]) else
  false

theorem textualCase (w : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 7).take 4 = ["יִלְבָּשׁ", "בַּד", "שֶׁהוּא", "עוֹלֶה"]) ∧
    (fitsBad true false = true ∧ fitsBad false w = false) := by
  refine ⟨by decide, ?_⟩
  cases w <;> decide

theorem consequence (g : Bool) :
    (inPassage «rav-zera» = true ∧
     (words.drop 18).take 4 = ["וְלֹא", "יַעֲלֶה", "עֲלֵיהֶם", "צֶמֶר"]) ∧
    (fitsBad g true = false) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.LinenThatGrowsSingly
