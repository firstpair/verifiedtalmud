import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 3:4:1–2. Stages: 0 on the road, 1 the Temple Mount, 2 the Temple courtyard. The fife plays until the Temple Mount; from there every bringer, even king Agrippas (the flag), carries the basket on his own shoulder. The mishna follows the verse: the priest takes the basket from the bringer’s hand, which happens only on reaching the courtyard. -/
namespace Talmud.FifeBasketsAndTheKing
open Catalog

def paragraph1 : List String := ["משנה:", "הֶחָלִיל", "מַכֶּה", "לִפְנֵיהֶם", "עַד", "שֶׁמַּגִּיעין", "לְהַר", "הַבָּיִת.", "הִגִּיעוּ", "לְהַר", "הַבָּיִת", "אֲפִילוּ", "אַגְרִיפַּס", "הַמֶּלֶךְ", "נוֹטֵל", "הַסָּל", "עַל", "כְּתֵיפוֹ", "וְנִכְנָס", "עַד", "שֶּׁהוּא", "מַגִּיעַ", "לָעֲזָרָה.", "הִגִּיעַ", "לָעֲזָרָה", "וְדִבְּרוּ", "הַלְּוִיִּם", "בַּשִׁיר", "אֲרוֹמִמְךָ", "יי", "כִּי", "דִילִיתָנִי", "וְלֹא", "שִׂמַּחְתָּ", "אוֹיְבַי", "לִי.", "הַגּוֹזְלוֹת", "שֶׁעַל", "הַסַּלִּים", "הָיוּ", "עוֹלוֹת", "וּמַה", "שֶׁבְּיָדָם", "נוֹתְנִין", "לַכֹּהֲנִים.", "עוֹדֵינוּ", "הַסַּל", "עַל", "כְּתֵיפוֹ", "קוֹרֵא", "מֵהִגַּדְתִּי", "הַיּוֹם", "לַיי", "אֱלֹהֶיךָ", "עַד", "שֶׁהוּא", "גוֹמֵר", "כָּל", "הַפָּרָשָׁה.", "רִבִּי", "יוּדָה", "אוֹמֵר", "עַד", "אֲרַמִּי", "אוֹבֵד", "אָבִי.", "הִגִּיעַ", "לַאֲרַמִּי", "אוֹבֵד", "אָבִי", "מוֹרִיד", "הַסַּל", "מִן", "כְּתֵיפוֹ", "וְאוֹחֲזוֹ", "בִּשְׂפָתָיו", "וְכֹהֵן", "מַנִּיחַ", "יָדוֹ", "תַּחְתָּיו", "וּמְנִיפוֹ.", "וְקוֹרֵא", "מֵאֲרַמִּי", "אוֹבֵד", "אָבִי", "עַד", "שֶׁהוּא", "גוֹמֵר", "כָּל", "הַפָּרָשָׁה.", "וּמַנִּיחוֹ", "בְּצַד", "הַמִּזְבֵּחַ", "וְהִשְׁתַּחֲוָה", "וְיָצָא.", "בָּרִאשׁוֹנָה", "כָּל", "מִי", "שֶׁהוּא", "יוֹדֵעַ", "לִקְרוֹת", "קוֹרֵא", "וְכָל", "מִי", "שֶׁאֵינוֹ", "יוֹדֵעַ", "לִקְרוֹת", "מַקְרִין", "לְפָנָיו.", "נִמְנְעוּ", "מִלְּהָבִיא", "הִתְקִינוּ", "שֶׁיְּהוּ", "מַקְרִין", "אֶת", "מִי", "שֶׁהוּא", "יוֹדֵעַ", "וְאֶת", "מִי", "שֶׁאֵינוֹ", "יוֹדֵעַ.", "הָעֲשִׁירִים", "מְבִיאִין", "אֶת", "בִּיכּוּרֵיהֶן", "בְּקָלָתוֹת", "שֶׁלְכֶּסֶף", "וְשֶׁלְזָהָב", "וְהָעֲנִיִים", "מְבִיאִין", "אוֹתָן", "בְּסַלֵּי", "נְצָרִים", "שֶׁלְעֲרָבָה", "קְלוּפָה", "וְהַסַּלִּים", "וְהַבִּיכּוּרִים", "נוֹתְנִים", "לַכֹּהֲנִים."]
def paragraph2 : List String := ["הלכה:", "רַב", "הוּנָא", "אָמַר", "כֵּינִי", "מַתְנִיתָא", "וְלָקַח", "הַכֹּהֵן", "הַטֶּנֶא", "מִיָּדֶיךָ."]

def words : List String := paragraph1 ++ paragraph2
abbrev fifePlays (stage : Nat) : Bool := stage < 1
abbrev onOwnShoulder (stage : Nat) (_king : Bool) : Bool := stage ≥ 1
abbrev priestTakes (stage : Nat) : Bool := stage ≥ 2

def inPassage (p : Person) : Bool :=
  if p = «agrippa» then decide ((words.drop 11).take 3 = ["אֲפִילוּ", "אַגְרִיפַּס", "הַמֶּלֶךְ"]) else
  if p = «rav-huna» then decide ((words.drop 141).take 3 = ["רַב", "הוּנָא", "אָמַר"]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((paragraph1.drop 59).take 2 = ["רִבִּי", "יוּדָה"]) else
  false

theorem textualCase (k : Bool) :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «agrippa» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 11).take 7 = ["אֲפִילוּ", "אַגְרִיפַּס", "הַמֶּלֶךְ", "נוֹטֵל", "הַסָּל", "עַל", "כְּתֵיפוֹ"]) ∧
    (fifePlays 0 = true ∧ fifePlays 1 = false ∧ onOwnShoulder 1 k = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases k <;> decide

theorem consequence  :
    (participant «rabbi-yehudah-b-ilai» = true) ∧
    ((inPassage «agrippa» = true ∧
     inPassage «rav-huna» = true ∧
     (words.drop 146).take 3 = ["וְלָקַח", "הַכֹּהֵן", "הַטֶּנֶא"]) ∧
    (priestTakes 2 = true ∧ priestTakes 1 = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  decide

end Talmud.FifeBasketsAndTheKing
