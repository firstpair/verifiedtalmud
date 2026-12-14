import VerifiedTalmud.Catalog
/-! 3:2:1–2. The first flag says the food is untithed ṭevel; the second that Second Tithe or dedicated food was redeemed. Untithed food or unredeemed food is excluded. The first flag says the House of Shammai’s view is followed; the second that the food is demay. The House of Shammai invalidates demay, so a mishna allowing an eruv of demay cannot follow them. -/
namespace Talmud.EruvWithDemaiAndTheHouses
open Catalog

def paragraph1 : List String := ["משנה:", "מְעָרְבִין", "בַּדְּמַאי", "וּבְמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁנִּיטְלָה", "תְרוּמָתוֹ", "וּבְמַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁנִּפְדּוּ.", "הַכֹּהֲנִים", "בַּחַלָּה", "וּבַתְּרוּמָה.", "אֲבָל", "לֹא", "בַטֶּבֶל", "וְלֹא", "בְמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁלֹּא", "נִיטְּלָה", "תְרוּמָתוֹ", "וְלֹא", "בְמַעֲשֵׂר", "שֵׁנִי", "וְהֶקְדֵּשׁ", "שֶׁלֹּא", "נִפְדּוּ.", "הַשּׁוֹלֵחַ", "אֶת", "עֵירוּבוֹ", "בְּיַד", "חֵרֵשׁ", "שׁוֹטֶה", "וְקָטָן", "אוֹ", "בְיַד", "מִי", "שֶׁאֵינוֹ", "מוֹדֶה", "בָעֵירוּב", "אֵינוֹ", "עֵירוּב.", "אִם", "אָמַר", "לְאַחֵר", "לְקַבְּלוֹ", "מִמֶּנּוּ", "הֲרֵי", "זֶה", "עֵירוּב:"]
def paragraph2 : List String := ["הלכה:", "פיס׳.", "מְעָרְבִין", "בַּדְּמַאי", "וּבְמַעֲשֵׂר", "רִאשׁוֹן", "כול׳.", "רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָּא", "בָעֵי.", "מַתְנִיתָה", "דְלֹא", "כְבֵית", "שַׁמַּי.", "דְּתַנִּינָן.", "וְשֶׁלְדְּמַאי.", "בֵּית", "שַׁמַּי", "פּוֹסְלִין", "וּבֵית", "הִלֵּל", "מַכְשִׁירִין.", "וְשֶׁלְמַעֲשֵׂר", "שֵׁינִי", "בִּירוּשָׁלֵם", "לֹא", "יִטּוֹל.", "וְאִם", "נָטַל.", "כָּשֵׁר."]

def words : List String := paragraph1 ++ paragraph2
abbrev validEruvFood (isTevel redeemed : Bool) : Bool := !isTevel && redeemed
abbrev demaiValid (houseOfShammai isDemai : Bool) : Bool := !(houseOfShammai && isDemai)

def inPassage (p : Person) : Bool :=
  if p = «rebbi-jacob-the-southerner» then decide ((words.drop 59).take 3 = ["רִבִּי", "יַעֲקֹב", "דְּרוֹמִיָּא"]) else
  false

theorem textualCase (t r : Bool) :
    (inPassage «rebbi-jacob-the-southerner» = true ∧
     (words.drop 14).take 9 = ["אֲבָל", "לֹא", "בַטֶּבֶל", "וְלֹא", "בְמַעֲשֵׂר", "רִאשׁוֹן", "שֶׁלֹּא", "נִיטְּלָה", "תְרוּמָתוֹ"]) ∧
    (validEruvFood t r = true ↔ t = false ∧ r = true) := by
  refine ⟨by decide, ?_⟩
  cases t <;> cases r <;> decide

theorem consequence (h : Bool) :
    (inPassage «rebbi-jacob-the-southerner» = true ∧
     (words.drop 69).take 5 = ["בֵּית", "שַׁמַּי", "פּוֹסְלִין", "וּבֵית", "הִלֵּל"]) ∧
    (demaiValid h true = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.EruvWithDemaiAndTheHouses
