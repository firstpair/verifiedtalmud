import VerifiedTalmud.Catalog
/-! 3:1:3. In the discussion of Rabbi Yonatan’s tradition, the necessity reading and the baker restriction differ only when local Jewish bread is unavailable and the other bread is from a private source. Every case meeting the reported Caesarean restriction meets the necessity condition. The text separately comments on practice, which this implication does not determine. -/
namespace Talmud.ManaBreadConcession
open Catalog

def words : List String := ["פִּיתָּן", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "בְשֵׁם", "רִבִּי", "יוֹנָתָן", "עוֹד", "הִיא", "מֵהִלְכוֹת", "שֶׁלָּעִימְעוּם", "הִיא.", "אָמַר", "רִבִּי", "יוֹסֵי", "קַשְׁיָיתָהּ", "קוֹמֵי", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "מַהוּ", "מֵהִלְכוֹת", "שֶׁלָּעִימְעוּם", "הִיא.", "כָּךְ", "אֲנִי", "אוֹמֵר", "בְּמָקוֹם", "שֶׁפַּת", "יִשְׂרָאֵל", "מְצוּיָה", "בְּדִין", "הוּא", "שֶׁתְּהֵא", "פַּת", "גּוֹיִם", "אֲסוּרָה", "וְעִימְעוּם", "עָלֶיהָ", "וְהִתִּירוּהָ.", "אוֹ", "בְּמָקוֹם", "שֶׁאֵין", "פַּת", "יִשְׂרָאֵל", "מְצוּיָה", "בְּדִין", "הוּא", "שֶׁתְּהֵא", "פַּת", "גּוֹיִם", "מוּתֶּרֶת", "וְעִימְעַמּוּ", "עָלֵיהָ", "וַאֲסָרוּהָ.", "אָמַר", "רִבִּי", "מָנָא", "וְיֵשּׁ", "עִימְעוּם", "לְאִיסּוּר.", "וּפַת", "לֹא", "כְתַבְשִׁילֵי", "גוֹיִם", "הִיא.", "כָּךְ", "אֲנִי", "אוֹמֵר", "בְּמָקוֹם", "שֶׁאֵין", "תַּבְשִׁילֵי", "יִשְׂרָאֵל", "מְצוּיִין", "בְּדִין", "הוּא", "שֶׁיְּהוּ", "תַבְשִׁילֵי", "גּוֹיִם", "מוּתָּרִין", "וְעִימְעַמּוּ", "עָלֵיהֶן", "וְאָסְרוּם.", "אֶלָּא", "כֵן", "הוּא", "בְּמָקוֹם", "שֶׁאֵין", "פַּת", "יִשְׂרָאֵל", "מְצוּיָה", "בְּדִין", "הוּא", "שֶׁתְּהֵא", "פַּת", "גּוֹיִם", "אֲסוּרָה", "וְעִימְעַמּוּ", "עָלֵיהָ", "וְהִתִּירוּהָ", "מִפְּנֵי", "חַיֵּי", "נֶפֶשׁ.", "רַבָּנִין", "דְּקַיסָרִין", "בְּשֵׁם", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "כְדִבְרֵי", "מִי", "שֶׁהוּא", "מַתִּיר", "וּבִלְבַד", "מִן", "הַפְּלָטוֹר.", "וְלָא", "עָבְדִינָן", "כֵּן."]

def broad (available : Bool) := !available
def narrow (available baker : Bool) := !available && baker

def inPassage (p : Person) : Bool :=
  if p = «rabbi-mana-(ii)» then decide ((words.drop 58).take 2 = ["רִבִּי", "מָנָא"]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 1).take 4 = ["רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yonatan» then decide ((words.drop 6).take 2 = ["רִבִּי", "יוֹנָתָן"]) else
  false

theorem textualCase (a b : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 88).take 17 = ["בְּמָקוֹם", "שֶׁאֵין", "פַּת", "יִשְׂרָאֵל", "מְצוּיָה", "בְּדִין", "הוּא", "שֶׁתְּהֵא", "פַּת", "גּוֹיִם", "אֲסוּרָה", "וְעִימְעַמּוּ", "עָלֵיהָ", "וְהִתִּירוּהָ", "מִפְּנֵי", "חַיֵּי", "נֶפֶשׁ."] ∧
     (words.drop 116).take 3 = ["וּבִלְבַד", "מִן", "הַפְּלָטוֹר."]) ∧
    (broad a ≠ narrow a b ↔ a = false ∧ b = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

theorem consequence (a b : Bool) :
    (inPassage «rabbi-mana-(ii)» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yonatan» = true ∧
     (words.drop 57).take 6 = ["אָמַר", "רִבִּי", "מָנָא", "וְיֵשּׁ", "עִימְעוּם", "לְאִיסּוּר."] ∧
     (words.drop 105).take 17 = ["רַבָּנִין", "דְּקַיסָרִין", "בְּשֵׁם", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "כְדִבְרֵי", "מִי", "שֶׁהוּא", "מַתִּיר", "וּבִלְבַד", "מִן", "הַפְּלָטוֹר.", "וְלָא", "עָבְדִינָן", "כֵּן."]) ∧
    ((narrow a b = true → broad a = true) ∧ (broad false ≠ narrow false false)) := by
  refine ⟨by decide, ?_⟩
  cases a <;> cases b <;> decide

end Talmud.ManaBreadConcession
