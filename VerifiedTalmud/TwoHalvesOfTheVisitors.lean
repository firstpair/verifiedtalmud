import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 3:2:2. After the Caesarean explanation of bath cloths, Abbahu transmits Yoḥanan’s exception. Test the subsequent explanation in which washing and wearing occur together on distinct garments. Use the equal halves in the question and give the room exactly one group’s capacity. Over two days everyone enters. With one session and a nonempty second group some must stay outside. Mana calls the answer restrictive. -/
namespace Talmud.TwoHalvesOfTheVisitors
open Catalog

def words : List String := ["הלכה:", "תַּנֵּי.", "בַּלְנָרֵי", "נָשִׁים", "מוּתָּר", "לְכַבְּסָן", "בַּמּוֹעֵד.", "הִיא", "בַּלְנָרֵי", "נָשִׁים", "הִיא", "בַּלְנָרֵי", "אֲנָשִׁים.", "מָהּוּ", "בַּלֵנָרֵי", "נָשִׁים.", "רַבָּנִן", "דְּקַיְסָרִין", "אָמְרֵי.", "אַנְטִינַיָיא.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מִי", "שֶׁאֵין", "לוֹ", "אֶלָּא", "חָלוּק", "אֶחָד", "מוּתָּר", "לְכַבְּסוֹ", "בַּמּוֹעֵד.", "אָמַר", "רִבִּי", "יוֹסֵה", "בֵּירִבִּי", "בּוּן.", "וּבִלְחוּד", "תְּרֵיי.", "דִּיהֵא", "שְׁלַח", "חַד", "וְלָבַשׁ", "חַד.", "בָּעוּן", "קוֹמֵי", "רִבִּי", "יוֹסֵה.", "בִּגְדֵי", "קְטַנִּים", "מַהֶן.", "אֲמַר", "לוֹן.", "כְּמִי", "שֶׁאֵין", "לוֹ", "אֶלָּא", "חְלוּק", "אֶחָד.", "בָּעוּן", "קוֹמוֹי.", "תַּנִּינָן.", "אֵין", "קוֹרְעִין", "וְלֹא", "חוֹלְצִין", "וְלֹא", "מַבְרִין", "אֶלָּא", "קְרוֹבָיו", "שֶׁלְמֵת.", "הֲוָות", "מַטְלָתֵיהּ", "זְעִירָא", "וּקְרִיבוֹיי", "בְּעָן", "מֵיעוֹל", "לְגַבֵּיהּ.", "מָהוּ", "דְּיַתְבוּן", "פַּלְגּוֹן", "מִן", "לְגֵיו", "וּפַלְגּוֹן", "מִן", "לַבַר.", "אֲמַר", "לוֹן.", "יַיעֲלוֹן", "פַּלְגּוֹן", "יוֹמָא", "דֵין", "וּפַלְגּוֹן", "לְמָחָר.", "אָמַר", "רִבִּי", "מָנָא.", "הֵן", "דַּהֲוִינָן", "סָבְרִין", "דּוּ", "מֵקַלְלָהּ", "חֲמִר."]


def equalGroups (visitors size : Nat) := visitors = size + size
def inRoom (today size : Nat) := min today size

def inPassage (p : Person) : Bool :=
  if p = «rabbis-of-caesarea» then decide ((words.drop 16).take 3 = ["רַבָּנִן", "דְּקַיְסָרִין", "אָמְרֵי."]) else
  if p = «rabbi-abahu» then decide ((words.drop 20).take 2 = ["רִבִּי", "אַבָּהוּ"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 22).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «mana-laundering» then decide ((words.drop 96).take 3 = ["אָמַר", "רִבִּי", "מָנָא."]) else
  false

theorem enoughToWear (n : Nat) :
    (inPassage «rabbis-of-caesarea» = true ∧
     inPassage «rabbi-abahu» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 16).take 4 = ["רַבָּנִן", "דְּקַיְסָרִין", "אָמְרֵי.", "אַנְטִינַיָיא."] ∧
     (words.drop 25).take 9 = ["מִי", "שֶׁאֵין", "לוֹ", "אֶלָּא", "חָלוּק", "אֶחָד", "מוּתָּר", "לְכַבְּסוֹ", "בַּמּוֹעֵד."] ∧
     (words.drop 39).take 7 = ["וּבִלְחוּד", "תְּרֵיי.", "דִּיהֵא", "שְׁלַח", "חַד", "וְלָבַשׁ", "חַד."]) ∧
    (1 ≤ n - 1 ↔ 2 ≤ n) := by
  refine ⟨by decide, ?_⟩
  omega

theorem roomAndDays (n k : Nat) :
    (inPassage «mana-laundering» = true ∧
     (words.drop 80).take 8 = ["מָהוּ", "דְּיַתְבוּן", "פַּלְגּוֹן", "מִן", "לְגֵיו", "וּפַלְגּוֹן", "מִן", "לַבַר."] ∧
     (words.drop 90).take 6 = ["יַיעֲלוֹן", "פַּלְגּוֹן", "יוֹמָא", "דֵין", "וּפַלְגּוֹן", "לְמָחָר."] ∧
     (words.drop 96).take 9 = ["אָמַר", "רִבִּי", "מָנָא.", "הֵן", "דַּהֲוִינָן", "סָבְרִין", "דּוּ", "מֵקַלְלָהּ", "חֲמִר."]) ∧
    (equalGroups n k → 0 < k → inRoom k k + inRoom k k = n ∧ inRoom n k < n ∧ n - inRoom n k = k) := by
  refine ⟨by decide, ?_⟩
  unfold equalGroups inRoom
  omega

end Talmud.TwoHalvesOfTheVisitors
