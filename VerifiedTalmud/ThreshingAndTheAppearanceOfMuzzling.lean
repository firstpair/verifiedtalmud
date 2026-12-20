import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 9:1:13, 9:1:15. The preceding discussion of vetch in Shimon’s name and Yose’s inference concern the violation itself. For the legumes and fenugreek distinguish it from a restriction based on appearance. Keep the status of the produce apart from the work being done. The first extension allows otherwise prohibited produce into the comparison. The next, by Eliezer ben Yaakov, includes trampling. Each can change a result without the other. -/
namespace Talmud.ThreshingAndTheAppearanceOfMuzzling
open Catalog

def paragraph13 : List String := ["הַמְּרַכֵּין", "בְּקִטְנִיּוֹת", "וּבְתִלְתָּן", "אֵינוֹ", "עוֹבֵר", "מִשּׁוּם", "בַּל", "תַּחְסוֹם", "שׁוֹר", "בְּדִישׁוֹ.", "אֲבָל", "אָסוּר", "מִפְּנֵי", "מַרְאִית", "הָעַיִן.", "אִית", "תַּנּוֹיֵי", "תַּנֵּי", "בְּדַיִישׁ", "שֶׁהוּא", "מוּתָּר", "לָךְ.", "אִית", "תַּנּוֹיֵי", "תַּנֵּי", "בְּדַיִישׁ", "שֶׁהוּא", "אָסוּר", "לָךְ."]
def paragraph15 : List String := ["הָדָא", "דְּתֵימַר", "בְּשֶׁאֵין", "בִּקְלִיפָּה", "הַחִיצוֹנָה", "בְּנוֹתֵן", "טַעַם.", "אֲבָל", "אִם", "יֵשׁ", "לָהּ", "אִית", "תַּנָּיֵי", "תַּנֵּי", "בְּדַיִישׁ", "שֶׁהוּא", "מוּתָּר", "לָךְ.", "מַתְנִיתָא", "תַּמָּן", "דְּאָמַר", "אַף", "בְּדַיִישׁ", "שֶׁהוּא", "אָסוּר", "לָךְ", "דְּתַנִּינָן", "תּוֹלֶה", "כְּפִיפוֹת", "בְּצַוָּאר", "בְהֵמָה."]
def context9s1p12 : List String := ["הַחוֹבֵט", "מְשׁוּבָּח.", "מִן", "מִי", "מְשׁוּבָּח.", "מִן", "הַדָּשׁ.", "הַדָּשׁ", "כֵּיצַד", "הוּא", "עוֹשֶׂה.", "תַּנֵּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "תּוֹלֶה", "לָהּ", "כַּרְשִׁינִין", "וְהֵן", "יָפִין", "לָהּ", "מִן", "הַכֹּל.", "אָמַר", "רִבִּי", "יוֹסֵי", "זֹאת", "אוֹמֶרֶת", "עָשָׂה", "כֵן", "בְּחוּלִין", "אֵינוֹ", "עוֹבֵר", "עָלָיו", "מִשּׁוּם", "בַּל", "תַּחְסוֹם."]
def context9s1p16 : List String := ["בְּדִישׁוֹ", "וְלֹא", "בְדוֹרְכוֹ.", "רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "אַף", "בְּדוֹרְכוֹ."]
def words : List String := paragraph13 ++ paragraph15

def restricted (actual appearance : Bool) := actual || appearance
def included (allowed broader : Bool) := allowed || broader
def test (ordinary tramples extended : Bool) := ordinary || (tramples && extended)

def inPassage (p : Person) : Bool :=
  if p = «shimon-bar-yochai» then decide ((context9s1p12.drop 11).take 4 = ["תַּנֵּי", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן"]) else
  if p = «rabbi-yose-b-zevida» then decide ((context9s1p12.drop 23).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי"]) else
  if p = «eliezer-ben-yaakov-threshing» then decide ((context9s1p16.drop 3).take 7 = ["רִבִּי", "לִיעֶזֶר", "בֶּן", "יַעֲקֹב", "אוֹמֵר", "אַף", "בְּדוֹרְכוֹ."]) else
  false

theorem twoGrounds (a p : Bool) :
    (inPassage «shimon-bar-yochai» = true ∧
     inPassage «rabbi-yose-b-zevida» = true ∧
     (context9s1p12.drop 15).take 3 = ["תּוֹלֶה", "לָהּ", "כַּרְשִׁינִין"] ∧
     (words.drop 0).take 10 = ["הַמְּרַכֵּין", "בְּקִטְנִיּוֹת", "וּבְתִלְתָּן", "אֵינוֹ", "עוֹבֵר", "מִשּׁוּם", "בַּל", "תַּחְסוֹם", "שׁוֹר", "בְּדִישׁוֹ."] ∧
     (words.drop 10).take 5 = ["אֲבָל", "אָסוּר", "מִפְּנֵי", "מַרְאִית", "הָעַיִן."]) ∧
    (restricted false true = true ∧ (restricted a p ≠ a ↔ a = false ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases p <;> decide

theorem distinctExtensions (a d t : Bool) :
    (inPassage «eliezer-ben-yaakov-threshing» = true ∧
     (words.drop 31).take 5 = ["בְּשֶׁאֵין", "בִּקְלִיפָּה", "הַחִיצוֹנָה", "בְּנוֹתֵן", "טַעַם."] ∧
     (words.drop 43).take 4 = ["בְּדַיִישׁ", "שֶׁהוּא", "מוּתָּר", "לָךְ."] ∧
     (words.drop 50).take 5 = ["אַף", "בְּדַיִישׁ", "שֶׁהוּא", "אָסוּר", "לָךְ"] ∧
     (words.drop 56).take 4 = ["תּוֹלֶה", "כְּפִיפוֹת", "בְּצַוָּאר", "בְהֵמָה."]) ∧
    ((included a true ≠ included a false ↔ a = false) ∧ (test d t true ≠ test d t false ↔ d = false ∧ t = true)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases d <;> cases t <;> decide

end Talmud.ThreshingAndTheAppearanceOfMuzzling
