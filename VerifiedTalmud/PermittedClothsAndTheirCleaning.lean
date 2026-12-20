import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:2:3. Read the pointed noun as barbers. For these cloths on the festival, distinguish permission to wash from the restriction on how to do it. Treat soda and soap as one option. Alongside the Caesarean gloss on bath cloths, the discussion gives Abbahu’s report from Yoḥanan on a single garment and Yose’s comparison for children. Use that comparison as sufficient need, holding other exceptions aside. Keep the barbers’ cloth case independent of personal need. -/
namespace Talmud.PermittedClothsAndTheirCleaning
open Catalog

def words : List String := ["תַּנֵּי.", "מִטְפְּחוֹת", "סַפָּרִים", "אֵין", "מְכַבְּסִין", "אוֹתָן", "בְּמֵי", "רַגְלַיִם.", "אֲבָל", "מְכַבְּסִין", "אוֹתָן", "בְּנֶתֶר", "וּבוֹרִית", "מִפְּנֵי", "הַכָּבוֹד."]
def context3s2p1 : List String := ["משנה:", "וְאֵילּוּ", "מְכַבְּסִין", "בַּמּוֹעֵד", "הַבָּא", "מִמְּדִינַת", "הַיָּם", "וּמִבֵּית", "הַשִּׁבְיָיה.", "וְהַיּוֹצֵא", "מִבֵּית", "הָאֲסוּרִין.", "וְהַמְנוּדֶּה", "שֶׁהִתִּירוּ", "לוֹ", "חֲכָמִים.", "וְכֵן", "מִי", "שֶׁנִּשְׁאַל", "לֶחָכָם", "וְהוּתַּר.", "מִטְפְּחוֹת", "הַיָּדַיִם", "וּמִטְפְּחוֹת", "הַסַּפָּרִים", "וּמִטְפְּחוֹת", "הַסְּפָג", "וְכָל", "הָעוֹלִין", "מִטּוּמְאָה", "לְטַהֲרָה", "הֲרֵי", "אֵילּוּ", "מוּתָּרִין", "וּשְׁאָר", "כָּל", "אָדָם", "אֲסוּרִין:"]
def context3s2p2 : List String := ["הלכה:", "תַּנֵּי.", "בַּלְנָרֵי", "נָשִׁים", "מוּתָּר", "לְכַבְּסָן", "בַּמּוֹעֵד.", "הִיא", "בַּלְנָרֵי", "נָשִׁים", "הִיא", "בַּלְנָרֵי", "אֲנָשִׁים.", "מָהּוּ", "בַּלֵנָרֵי", "נָשִׁים.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרֵי.", "אַנְטִינַיָיא.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִי", "שֶׁאֵין", "לוֹ", "אֶלָּא", "חָלוּק", "אֶחָד", "מוּתָּר", "לְכַבְּסוֹ", "בַּמּוֹעֵד.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "וּבִלְחוּד", "תְּרֵיי.", "דִּיהֵא", "שְׁלַח", "חַד", "וְלָבַשׁ", "חַד.", "בָּעוּן", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "בִּגְדֵי", "קְטַנִּים", "מַהֶן.", "אֲמַר", "לוֹן.", "כְּמִי", "שֶׁאֵין", "לוֹ", "אֶלָּא", "חְלוּק", "אֶחָד.", "בָּעוּן", "קוֹמוֹי.", "תַּנִּינָן.", "אֵין", "קוֹרְעִין", "וְלֹא", "חוֹלְצִין", "וְלֹא", "מַבְרִין", "אֶלָּא", "קְרוֹבָיו", "שֶׁלְמֵת.", "הֲוָות", "מַטְלָתֵיהּ", "זְעִירָא", "וּקְרִיבוֹיי", "בְּעָן", "מֵיעוֹל", "לְגַבֵּיהּ.", "מָהוּ", "דְּיַתְבוּן", "פַּלְגּוֹן", "מִן", "לְגֵיו", "וּפַלְגּוֹן", "מִן", "לַבַר.", "אֲמַר", "לוֹן.", "יַיעֲלוֹן", "פַּלְגּוֹן", "יוֹמָא", "דֵין", "וּפַלְגּוֹן", "לְמָחָר.", "אָמַר", "רִבִּי", "מָנָא.", "הֵן", "דַּהֲוִינָן", "סָבְרִין", "דּוּ", "מֵקַלְלָהּ", "חֲמִר."]


inductive Wash where
  | urine | sodaAndSoap
  deriving DecidableEq
def cloth (listed : Bool) (w : Wash) := listed && decide (w = .sodaAndSoap)
def need (one child : Bool) := one || child

def inPassage (p : Person) : Bool :=
  if p = «rabbis-of-caesarea» then decide ((context3s2p2.drop 16).take 4 = ["רַבָּנִן", "דְּקַיְסָרִין", "אָמְרֵי.", "אַנְטִינַיָיא."]) else
  if p = «rabbi-abahu» then decide ((context3s2p2.drop 20).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((context3s2p2.drop 22).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «yose-laundering» then decide ((context3s2p2.drop 46).take 4 = ["בָּעוּן", "קוֹמֵי", "רִבִּי", "יוֹסֵה."]) else
  false

theorem respectForTheCloth (l : Bool) :
    ((context3s2p1.drop 21).take 6 = ["מִטְפְּחוֹת", "הַיָּדַיִם", "וּמִטְפְּחוֹת", "הַסַּפָּרִים", "וּמִטְפְּחוֹת", "הַסְּפָג"] ∧
     (words.drop 1).take 7 = ["מִטְפְּחוֹת", "סַפָּרִים", "אֵין", "מְכַבְּסִין", "אוֹתָן", "בְּמֵי", "רַגְלַיִם."] ∧
     (words.drop 8).take 7 = ["אֲבָל", "מְכַבְּסִין", "אוֹתָן", "בְּנֶתֶר", "וּבוֹרִית", "מִפְּנֵי", "הַכָּבוֹד."]) ∧
    (cloth l .urine ≠ cloth l .sodaAndSoap ↔ l = true) := by
  refine ⟨by decide, ?_⟩
  cases l <;> decide

theorem twoRoutes (g : Bool) :
    (inPassage «rabbis-of-caesarea» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «yose-laundering» = true ∧
     (context3s2p1.drop 21).take 6 = ["מִטְפְּחוֹת", "הַיָּדַיִם", "וּמִטְפְּחוֹת", "הַסַּפָּרִים", "וּמִטְפְּחוֹת", "הַסְּפָג"] ∧
     (context3s2p2.drop 55).take 6 = ["כְּמִי", "שֶׁאֵין", "לוֹ", "אֶלָּא", "חְלוּק", "אֶחָד."] ∧
     (words.drop 8).take 7 = ["אֲבָל", "מְכַבְּסִין", "אוֹתָן", "בְּנֶתֶר", "וּבוֹרִית", "מִפְּנֵי", "הַכָּבוֹד."]) ∧
    (need g true = cloth true .sodaAndSoap ∧ (need g false ≠ cloth true .sodaAndSoap ↔ g = false)) := by
  refine ⟨by decide, ?_⟩
  cases g <;> decide

end Talmud.PermittedClothsAndTheirCleaning
