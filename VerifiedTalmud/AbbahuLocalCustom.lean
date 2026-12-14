import VerifiedTalmud.Catalog
/-! 8:1:8–9. Count wine, sanctification, lamp and separation. A true flag marks Tiberias and a false flag the south. He would not differ from a sage in that sage’s own place. -/
namespace Talmud.AbbahuLocalCustom
open Catalog

def paragraph8 : List String := ["יוֹם", "טוֹב", "שֶׁחָל", "לִהְיוֹת", "בְּמוֹצָאֵי", "שַׁבָּת.", "רִבִּי", "יוֹחָנָן", "אָמַר", "יק״נה", "יַיִן", "קִידּוּשׁ", "נֵר", "הַבְדָּלָה.", "חָנִין", "בַּר", "בָּא", "אָמַר", "בְּשֵׁם", "רַב", "יַיִן", "קִידּוּשׁ", "נֵר", "הַבְדָּלָה", "סוּכָּה", "וּזְמָן.", "רִבִּי", "חֲנִינָא", "אָמַר", "[נהי״ק.", "אַתְיָא", "דִּשְׁמוּאֵל]", "כַּהֲדָא", "דְרִבִּי", "חֲנִינָא", "דְּאָמַר", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "מֶלֶךְ", "יוֹצֵא", "וְשִׁלְטוֹן", "נִכְנַס", "מְלַוִּין", "אֶת", "הַמֶּלֶךְ", "וְאַחַר", "כַּךְ", "מַכְנִיסין", "אֶת", "הַשִּׁלְטוֹן.", "לֵוִי", "אָמַר", "ינה״ק.", "מִסְתַּבְּרָא", "דְּלֵוִי", "אָמַר", "מֵעֵין", "שְׁנֵיהֶם.", "רִבִּי", "זְעִירָא", "בְּעָא", "קוֹמֵי", "רִבִּי", "יוֹסֵי", "הֵיךְ", "עָבְדִּין", "עוּבְדָּא.", "אָמַר", "לֵיהּ", "כְּרַב", "וּכְרִבִּי", "יוֹחָנָן.", "וְכֵן", "נְפַק", "עוּבְדָּא", "כְּרַב", "וּכְרִבִּי", "יוֹחָנָן."]
def paragraph9 : List String := ["רִבִּי", "אַבָּהוּ", "כַּד", "הֲוָה", "אָזִיל", "לִדְרוֹמָה", "הֲוָה", "עֲבִד", "כְּרִבִי", "חֲנִינָא.", "וְכַד", "הֲוָה", "נָחִית", "לְטִיבֵּרִיָּא", "הֲוָה", "עֲבִד", "כְּרִבִי", "יוֹחָנָן.", "דְּלָא", "מִפְלַג", "עַל", "בַּר", "נַשׁ", "בְּאַתְרֵיהּ."]

def words : List String := paragraph8 ++ paragraph9
abbrev followed (tiberias : Bool) : Person := if tiberias then «rabbi-yochanan-b-napacha» else «rabbi-chanina-b-chama»

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 7).take 1 = ["יוֹחָנָן"]) else
  if p = «rav» then decide ((words.drop 18).take 2 = ["בְּשֵׁם", "רַב"]) else
  if p = «rabbi-chanina-b-chama» then decide ((words.drop 27).take 1 = ["חֲנִינָא"]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 40).take 3 = ["יְהוֹשֻׁעַ", "בֶּן", "לֵוִי"]) else
  if p = «rabbi-abahu» then decide ((words.drop 84).take 1 = ["אַבָּהוּ"]) else
  false

theorem textualCase (w k l h : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 10).take 4 = ["יַיִן", "קִידּוּשׁ", "נֵר", "הַבְדָּלָה."]) ∧
    (w = 1 → k = 1 → l = 1 → h = 1 → w + k + l + h = 4) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rav» = true ∧
     inPassage «rabbi-chanina-b-chama» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-abahu» = true ∧
     (words.drop 89).take 4 = ["הֲוָה", "עֲבִד", "כְּרִבִי", "חֲנִינָא."] ∧
     (words.drop 97).take 4 = ["הֲוָה", "עֲבִד", "כְּרִבִי", "יוֹחָנָן."]) ∧
    (followed true = «rabbi-yochanan-b-napacha» ∧ followed false = «rabbi-chanina-b-chama») := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.AbbahuLocalCustom
