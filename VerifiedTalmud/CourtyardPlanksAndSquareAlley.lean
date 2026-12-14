import VerifiedTalmud.Catalog
/-! 1:1:17–18. Rabbi requires one plank and the Sages two; the ruling adds that each plank be four handbreadths. The lengths four and five are illustrations. In the Caesarean version Rav told Shmuel that any excess of length over width suffices, and Shmuel followed him forty times for it. -/
namespace Talmud.CourtyardPlanksAndSquareAlley
open Catalog

def paragraph17 : List String := ["רִבִּי", "זְעוּרָה", "בָעֵי.", "חָצֵר", "בָּמַה", "הִיא", "נִיתֶּרֶת.", "אַשְׁכָּח", "תַּנֵּי.", "רִבִּי", "אוֹמֵר.", "בְּפַס", "אֶחָד.", "וַחֲכָמִים", "אוֹמְרִים.", "בִּשְׁנֵי", "פַסִּין.", "רַב", "יִרְמְיָה", "בְשֵׁם", "רִבִּי", "חִיָיה.", "הֲלָכָה", "כְדִבְרֵי", "הָאוֹמֵר.", "בִּשְׁנֵי", "פַסִּים.", "וֹבִלְבַד", "פַּס", "שֶׁלְאַרְבָּעָה", "טְפָחִים", "מִיכָּן", "וּפַס", "שֶׁלְאַרְבָּעָה", "טְפָחִים", "מִיכָּן.", "רִבִּי", "יוֹסֵה", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "הֲלָכָה", "כְדִבְרֵי", "הָאוֹמֵר.", "בִּשְׁנֵי", "פַסִּין.", "וַאֲנִי", "אוֹמֵר.", "בְּפַס", "אֶחָד.", "וֹבִלְבַד", "פַּס", "שֶׁלְאַרְבָּעָה", "טְפָחִים", "מִיכָּן", "וּפַס", "שֶׁלְאַרְבָּעָה", "טְפָחִים", "מִיכָּן.", "וְאֵין", "כָּאן", "אֶלָּא", "פַּס", "שְׁלֹשָׁה", "טְפָחִים", "מִיכָּן", "וּשְׁלֹשָׁה", "טְפָחִים", "מִיכָּן.", "הֲוֵי", "דוּ", "אָמַר", "בְּשֵׁם", "רִבִּי", "יוֹחָנָן.", "פַּס", "וְכָל", "שֶׁהוּ", "מִיכָּן", "וּפַס", "וְכָל", "שֶׁהוּא", "מִיכָּן."]
def paragraph18 : List String := ["רִבִּי", "זְעוּרָא", "רַב", "חוּנָא", "בְשֵׁם", "רַב.", "מָבוֹי", "שֶׁאָרְכּוֹ", "וְרָחְבּוֹ", "שָׁוִין", "אֵינָן", "נִיתָּרוֹת", "בְּלֶחִי", "וְקוֹרָה", "אֶלָּא", "בְפַסִּים", "כְּחָצֵר.", "שְׁמָעָהּ", "שְׁמוּאֵל", "מִינֵּיהּ", "וּלְעָתָהּ", "בַּתְרֵיהּ", "אַרְבָּעִין", "זִימְנִין.", "רַבָּנִין", "דְּקַיְסָרִין", "לָא", "אָמְרִין", "כֵּן.", "אֶלָּא", "שְׁמוּאֵל", "שְׁאִיל", "לְרַב.", "כַּמָּה", "יְהֵא", "אוֹרְכָן", "יוֹתֵר", "עַל", "רָחְבָּן.", "אַגִּיב", "וַאֲמַר", "לֵיהּ.", "כָּל", "שֶׁהוּא.", "וּלְעִיתָהּ", "בַּתְרֵיהּ", "אַרְבָּעִין", "זִימְנִין.", "דְּאַת", "מְבָעֵי", "רַב", "וְלָא", "מַשְׁכַּח", "יָתֵיהּ."]

def words : List String := paragraph17 ++ paragraph18
abbrev needsPlanks (length width : Nat) : Bool := decide (length ≤ width)

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 9).take 2 = ["רִבִּי", "אוֹמֵר."]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 38).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן."]) else
  if p = «rav-zera» then decide ((words.drop 83).take 4 = ["רִבִּי", "זְעוּרָא", "רַב", "חוּנָא"]) else
  if p = «rav-huna» then decide ((words.drop 85).take 3 = ["רַב", "חוּנָא", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 87).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «shmuel-(amora)» then decide ((words.drop 100).take 2 = ["שְׁמָעָהּ", "שְׁמוּאֵל"]) else
  false

theorem textualCase (r s w : Nat) :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 13).take 4 = ["וַחֲכָמִים", "אוֹמְרִים.", "בִּשְׁנֵי", "פַסִּין."]) ∧
    (r = 1 → s = 2 → w = 4 → r < s ∧ s * 4 = 2 * w) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabi» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav-zera» = true ∧
     inPassage «rav-huna» = true ∧
     inPassage «rav» = true ∧
     inPassage «shmuel-(amora)» = true ∧
     (words.drop 89).take 11 = ["מָבוֹי", "שֶׁאָרְכּוֹ", "וְרָחְבּוֹ", "שָׁוִין", "אֵינָן", "נִיתָּרוֹת", "בְּלֶחִי", "וְקוֹרָה", "אֶלָּא", "בְפַסִּים", "כְּחָצֵר."]) ∧
    (needsPlanks 4 4 = true ∧ needsPlanks 5 4 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CourtyardPlanksAndSquareAlley
