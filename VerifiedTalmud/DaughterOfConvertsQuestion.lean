import VerifiedTalmud.CatalogAdditions
import VerifiedTalmud.Catalog
/-! 8:2:10. Rabbi Hoshaya excludes two already classified cases. With convert parentage given, the separate question survives only if neither prior classification settles it. Treating the daughter as an ordinary Israelite eliminates the open case. The separate classification cited from Rabbi Yehuda matters only with convert parentage and no personal conversion. -/
namespace Talmud.DaughterOfConvertsQuestion
open Catalog

def words : List String := ["דִּלֹמָה.", "רִבִּי", "הוֹשַׁעְיָה", "רוֹבָה", "וְרִבִּי", "יוּדָן", "נְשִׂיָיא", "הֲווֹן", "יְתִיבִין.", "רָהַט", "רִבִּי", "יוֹחָנָן", "וְלָחַשׁ", "לֵיהּ", "בְּאוּדְנָא", "דְּרִבִּי", "הוֹשַׁעְיָה", "רוֹבָא.", "פְּצוּעַ", "דַּכָּא", "כֹהֵן", "מַהוּ", "שֶׁיִּשָּׂא", "בַת", "גֵּרִים.", "אָמַר", "לֵיהּ.", "מַה", "אָמַר", "לָךְ.", "אָמַר", "לֵיהּ.", "מִילָּה", "דְנַגָּר", "בַּר", "נַגָּרִין", "לֹא", "מְפָרֵיק", "לֵיהּ.", "לֹא", "אָמַר", "לִי", "גִּיּוֹרֶת", "שֶׁהִיא", "כְזוֹנָה", "אֶצְלוֹ.", "וְלֹא", "בַת", "יִשְׂרָאֵל", "שֶׁהִיא", "כְחַלָּלָה.", "לֹא", "אָמַר", "לִי", "אֶלָּא", "בַת", "גֵּרִים.", "וּבַת", "גֵּרִים", "לֹא", "כְיִשְׂרָאֵל", "הִיא.", "פָּתַר", "לָהּ", "כְּרִבִּי", "יוּדָה.", "דְּרִבִּי", "יוּדָה", "אוֹמֵר.", "בַּת", "גֵּר", "זָכָר", "כְּבַת", "חָלָל", "זָכָר."]

def openCase (convert herselfIsraelite parentConvert : Bool) := !convert && !herselfIsraelite && parentConvert

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 10).take 2 = ["רִבִּי", "יוֹחָנָן"]) else
  if p = «rebbi-hoshaia-the-father-of-the-mishnah» then decide ((words.drop 15).take 3 = ["דְּרִבִּי", "הוֹשַׁעְיָה", "רוֹבָא."]) else
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 64).take 2 = ["כְּרִבִּי", "יוּדָה."]) else
  false


def participant (p : Person) : Bool :=
  if p = «rabbi-yehudah-nesia-(ii)» then decide ((words.drop 4).take 3 = ["וְרִבִּי", "יוּדָן", "נְשִׂיָיא"]) else
  false

theorem textualCase (c i : Bool) :
    (participant «rabbi-yehudah-nesia-(ii)» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 39).take 7 = ["לֹא", "אָמַר", "לִי", "גִּיּוֹרֶת", "שֶׁהִיא", "כְזוֹנָה", "אֶצְלוֹ."] ∧
     (words.drop 46).take 5 = ["וְלֹא", "בַת", "יִשְׂרָאֵל", "שֶׁהִיא", "כְחַלָּלָה."] ∧
     (words.drop 51).take 6 = ["לֹא", "אָמַר", "לִי", "אֶלָּא", "בַת", "גֵּרִים."]) ∧
    (openCase c i true = true ↔ c = false ∧ i = false)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases i <;> decide

theorem consequence (c p : Bool) :
    (participant «rabbi-yehudah-nesia-(ii)» = true) ∧
    ((inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rebbi-hoshaia-the-father-of-the-mishnah» = true ∧
     inPassage «rabbi-yehudah-b-ilai» = true ∧
     (words.drop 57).take 5 = ["וּבַת", "גֵּרִים", "לֹא", "כְיִשְׂרָאֵל", "הִיא."] ∧
     (words.drop 62).take 4 = ["פָּתַר", "לָהּ", "כְּרִבִּי", "יוּדָה."] ∧
     (words.drop 69).take 6 = ["בַּת", "גֵּר", "זָכָר", "כְּבַת", "חָלָל", "זָכָר."]) ∧
    (openCase c true p ≠ openCase c false p ↔ c = false ∧ p = true)) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases c <;> cases p <;> decide

end Talmud.DaughterOfConvertsQuestion
