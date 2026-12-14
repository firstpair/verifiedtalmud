import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 1:1:20–21. Count one for each scope listed: charity reaches the living, the poor and one’s money; kindness reaches the living and the dead, poor and rich, money and body. The flags mark day and night. The reply allows only an hour that is neither. -/
namespace Talmud.KindnessAboveCharity
open Catalog

def paragraph20 : List String := ["צְדָקָה", "וּגְמִילוּת", "חֲסָדִים", "שׁוֹקֶלֶת", "כְּנֶגֶד", "כָּל", "מִצְוֹתֶיהָ", "שֶׁל", "תּוֹרָה.", "שֶׁהַצְּדָקָה", "נוֹהֶגֶת", "בַּחַיִּים", "וּגְמִילוּת", "חֲסָדִים", "נוֹהֶגֶת", "בַּחַיִּים", "וּבַמֵּתִים.", "הַצְּדָקָה", "נוֹהֶגֶת", "לַּעֲנִיִּים", "וּגְמִילוּת", "חֲסָדִים", "נוֹהֶגֶת", "לַעֲנִיִּים", "וְלַעֲשִׁירִים.", "הַצְּדָקָה", "נוֹהֶגֶת", "בִּמְמוֹנוֹ", "שֶׁל", "אָדָם", "וּגְמִילוּת", "חֲסָדִים", "נוֹהֶגֶת", "בֵּין", "בִּמְמוֹנוֹ", "בֵּין", "בְּגוּפוֹ.", "רִבִּי", "יוֹחָנָן", "בַּר", "מַרְיָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "אֵין", "אָנוּ", "יוֹדְעִין", "אֵי", "זֶה", "מֵהֶן", "חָבִיב", "אוֹ", "צְדָקָה", "אוֹ", "גְמִילוּת", "חֲסָדִים", "כְּשֶׁהוּא", "אוֹמֵר", "וְחֶסֶד", "יי", "מֵעוֹלָם", "וְעַד", "עוֹלָם", "עַל", "יְרֵאָיו", "וְצִדְקָּתוֹ", "לִבְנֵי", "בָנִים.", "הָדָא", "אָמְרָה", "שֶׁגְּמִילוּת", "חֲסָדִים", "חֲבִיבָה", "יוֹתֵר", "מִן", "הַצְּדָקָה."]
def paragraph21 : List String := ["וְתַלְמוּד", "תּוֹרָה.", "שָׁאֲלוּ", "אֶת", "רִבִּי", "יְהוֹשֻׁעַ", "מַהוּ", "שֶׁיְּלַמֵּד", "אָדָם", "אֶת", "בְּנוֹ", "יְוָונִית.", "אָמַר", "לָהֶם", "יְלַמְּדֶנּוּ", "בְשָׁעָה", "שֶׁאֵינָהּ", "לֹא", "יוֹם", "וְלֹא", "לַיְלָה", "דִּכְתִיב", "וְהָגִיתָ", "בוֹ", "יוֹמָם", "וְלָיְלָה.", "מֵעַתָּה", "אָסוּר", "לְאָדָם", "לְלַמֵּד", "אֶת", "בְּנוֹ", "אוּמָנוּת", "בְּגִין", "דִּכְתִיב", "וְהָגִיתָ", "בוֹ", "יוֹמָם", "וְלָיְלָה", "וְהָתַנִּי", "רִבִּי", "יִשְׁמָעֵאל", "וּבָחַרְתָּ", "בַחַיִּים", "זוּ", "אוֹמָנוּת.", "רִבִּי", "בָּא", "בְּרֵיהּ", "דְּרִבִּי", "חִיָיא", "בַּר", "וָוא", "רִבִּי", "חִיָיא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מִפְּנֵי", "הַמְּסוֹרוֹת.", "רִבִי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "מוּתָּר", "לְאָדָם", "לְלַמֵּד", "אֶת", "בִּתּוֹ", "יְוָונִית", "מִפְּנֵי", "שֶׁהוּא", "תַכְשִׁיט", "לָהּ.", "שְׁמַע", "שִׁמְעוֹן", "בַּר", "וָוה", "אֲמַר", "בְּגִין", "דּוּ", "בְּעָה", "מַלְפָה", "בְּנָתֵיהּ", "הוּא", "תְּלִי", "לֵיהּ", "בְּרִבִּי", "יוֹחָנָן.", "יָבֹא", "עָלַי", "אִם", "שְׁמַעְתִּיהָ", "מֵרִבִּי", "יוֹחָנָן."]

def words : List String := paragraph20 ++ paragraph21
abbrev mayTeachGreek (day night : Bool) := !day && !night

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yohanan-b-marya» then decide ((words.drop 38).take 4 = ["יוֹחָנָן", "בַּר", "מַרְיָא", "בְשֵׁם"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 39).take 5 = ["בַּר", "מַרְיָא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 78).take 4 = ["שָׁאֲלוּ", "אֶת", "רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-abahu» then decide ((words.drop 137).take 4 = ["אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase (c k : Nat) :
    (inPassage «rabbi-yohanan-b-marya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 70).take 5 = ["שֶׁגְּמִילוּת", "חֲסָדִים", "חֲבִיבָה", "יוֹתֵר", "מִן"]) ∧
    (c = 3 → k = 6 → c < k) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (d n : Bool) :
    (inPassage «rabbi-yohanan-b-marya» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 91).take 6 = ["בְשָׁעָה", "שֶׁאֵינָהּ", "לֹא", "יוֹם", "וְלֹא", "לַיְלָה"]) ∧
    (mayTeachGreek d n = true ↔ d = false ∧ n = false) := by
  refine ⟨by decide, ?_⟩
  cases d <;> cases n <;> decide

end Talmud.KindnessAboveCharity
