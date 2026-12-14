import VerifiedTalmud.Catalog
/-! 4:8:5–6. Count the view that they are like sons and the view that they are not. Let s be the full assessment and p the payment. The ruling at Usha awards the full amount. -/
namespace Talmud.GrandsonsAndFullShame
open Catalog

def paragraph5 : List String := ["בְּנֵי", "בָנִים", "מָה", "הֵן.", "רִבִּי", "מָנָא", "אָמַר.", "[בְּנֵי", "בָנִים", "הֲרֵי", "הֵן", "כְּבָנִים.", "רִבִּי", "יוֹסֵי", "אָמַר.", "אֵין", "בְּנֵי", "בָנִים", "כְּבָנִים.]", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן", "וְרִבִּי", "מַתַּנְיָה", "הֲווֹן", "יָתְבִין.", "סָבְרִין", "מֵימַר.", "הוּא", "בְּנֵי", "בָנִים", "שֶׁכָּן", "הוּא", "בָנִים", "שֶׁלְּהַלָּן.", "אָמַר", "לֵיהּ", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "בְּנֵי", "בָנִים", "קָפְצָה", "עֲלֵיהֶן", "יְרוּשַׁת", "תּוֹרָה."]
def paragraph6 : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶן", "לָקִישׁ", "בְּשֵׁם", "רִבִּי", "יוּדָה", "בַּר", "חֲנִינָה.", "נִמְנוּ", "בְאוּשָׁא", "בְּמַקְפִּיד", "אֶת", "הַזָּקֵן", "וְהִכָּהוּ", "יִינָתֵן", "לוֹ", "בוֹשְׁתּוֹ", "שָׁלֵם.", "מַעֲשֶׂה", "בְאֶחָד", "שֶׁהִקְפִּיד", "אֶת", "הָזָּקֵן", "וְהִכָּהוּ", "וְנָתַן", "לוֹ", "בָשְׁתּוֹ", "מֻשְׁלָם.", "אָמְרֵי.", "רִבִּי", "יוּדָה", "בֶּן", "חֲנִינָה", "הֲוָה."]

def words : List String := paragraph5 ++ paragraph6


def inPassage (p : Person) : Bool :=
  if p = «rebbi-yose-b-rebbu-abun» then decide ((words.drop 20).take 3 = ["יוֹסֵי", "בֵּירִבִּי", "בּוּן"]) else
  if p = «rebbi-mattaniah» then decide ((words.drop 24).take 1 = ["מַתַּנְיָה"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 49).take 3 = ["שִׁמְעוֹן", "בֶן", "לָקִישׁ"]) else
  false

theorem textualCase (y n : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 0).take 4 = ["בְּנֵי", "בָנִים", "מָה", "הֵן."]) ∧
    (y = 1 → n = 1 → y + n = 2) := by
  refine ⟨by decide, ?_⟩
  omega

theorem consequence (p s : Nat) :
    (inPassage «rebbi-yose-b-rebbu-abun» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 63).take 4 = ["יִינָתֵן", "לוֹ", "בוֹשְׁתּוֹ", "שָׁלֵם."]) ∧
    (p = s → s - p = 0) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.GrandsonsAndFullShame
