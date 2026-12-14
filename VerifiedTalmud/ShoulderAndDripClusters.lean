import VerifiedTalmud.Catalog
/-! 7:3:2–3. A true flag means it fell during the harvest. Rabbi Shmuel bar Avudoma answers the related question about gleanings; the questioner Ḥilfai is not linked. The flags record whether the cluster has a shoulder and whether it has a hanging tip. -/
namespace Talmud.ShoulderAndDripClusters
open Catalog

def paragraph2 : List String := ["הלכה:", "הָדָא", "אָמְרָה", "פֶּרֶט", "בִּנְשִׁירָתוֹ", "קָדֵשׁ.", "לֵית", "הָדָא", "פְּשִׁיטָא", "שִׁאִילְתֵּיהּ", "דְּחִלְפַי", "[דְּחִלְפַי]", "שְׁאַל", "לֶקֶט", "בִּנְשִׁירָתוֹ", "מַהוּ", "שֶׁיְּקַדֵּשׁ.", "אָמַר", "רִבִּי", "שְׁמוּאֵל", "בַּר", "אֶבוּדוּמָא", "שַׁנְיָיא", "הִיא", "שֶׁהִיא", "גָרַם", "לוֹ", "שֶׁלֹּא", "יֵרֵד", "לָאָרֶץ."]
def paragraph3 : List String := ["אֵי", "זוּ", "הִיא", "עוֹלֵלוֹת", "כָּל", "שֶׁאֵין", "לָהּ", "לֹא", "כָתֵף", "וְלֹא", "נָטֵף", "יֵשׁ", "לָהּ", "כָתֵף", "אֲבָל", "לֹא", "נָטֵף", "נָטֵף", "אֲבָל", "לֹא", "כָתֵף", "לְבַעַל", "הַבַּיִת.", "וְאִם", "סָפֵק", "לָעֲנִיִים.", "אֵי", "זוּ", "הִיא", "כָתֵף", "פְּסִיגִין", "זוּ", "עַל", "גַּבֵּי", "זוּ.", "אֵי", "זוּ", "הִיא", "נָטֵף", "תְּלוּיוֹת", "בְּשִׁיזְרָה", "וְיוֹרְדוֹת."]

def words : List String := paragraph2 ++ paragraph3
abbrev olelet (shoulder drip : Bool) := !shoulder && !drip
abbrev poorOwn (fellInHarvest : Bool) := fellInHarvest

def inPassage (p : Person) : Bool :=
  if p = «rebbi-samuel-b-eudaimon» then decide ((words.drop 19).take 3 = ["שְׁמוּאֵל", "בַּר", "אֶבוּדוּמָא"]) else
  false

theorem textualCase (f : Bool) :
    (inPassage «rebbi-samuel-b-eudaimon» = true ∧
     (words.drop 1).take 4 = ["הָדָא", "אָמְרָה", "פֶּרֶט", "בִּנְשִׁירָתוֹ"]) ∧
    (poorOwn f = true ↔ f = true) := by
  refine ⟨by decide, ?_⟩
  cases f <;> decide

theorem consequence (s d : Bool) :
    (inPassage «rebbi-samuel-b-eudaimon» = true ∧
     (words.drop 34).take 7 = ["כָּל", "שֶׁאֵין", "לָהּ", "לֹא", "כָתֵף", "וְלֹא", "נָטֵף"]) ∧
    (olelet s d = true ↔ s = false ∧ d = false) := by
  refine ⟨by decide, ?_⟩
  cases s <;> cases d <;> decide

end Talmud.ShoulderAndDripClusters
