import VerifiedTalmud.Catalog
/-! 6:1:8. Apart from the household dispensation, fixing the mirror to the wall changes the outcome only on Rabbi’s view. Treating the separately reported permission for Rabbi’s household as an exception removes the difference between the two rulings there. Elsewhere a fixed mirror still separates them. -/
namespace Talmud.TheWallMirrorException
open Catalog

def words : List String := ["אֵין", "רוֹאִין", "בַּמִּרְאֶה", "בַשַּׁבָּת.", "אִם", "הָיְתָה", "קְבוּעָה", "בַכּוֹתֶל.", "רִבִּי", "מַתִּיר.", "וַחֲכָמִים", "אוֹסְרִין.", "רִבִּי", "אָחָא", "בְשֵׁם", "רִבִּי", "בָּא.", "טַעֲמֵיהּ", "דְּהָדֵין", "דְּאָסַר.", "פְּעָמִים", "שֶׁהִיא", "רוֹאָה", "נֵימָא", "אַחַת", "לְבָנָה", "וְהִיא", "תוֹלְשָׁתָהּ", "וְהִיא", "בָאָה", "לִידֵי", "חִיוּב", "חַטָּאת.", "וְהָאִישׁ", "אֲפִילוּ", "בַחוֹל", "אָסוּר.", "שֶׁאֵינָהּ", "דֶרֶךְ", "כָּבוֹד.", "שְׁלֹשָׁה", "דְבָרִים", "הִתִּירוּ", "לְבֵית", "רִבִּי.", "שֶׁיְּהוּ", "רוֹאִין", "בַּמִּרְאֶה.", "וְשֶׁיְּהוּ", "מְסַפְּרִין", "קוֹמֵי.", "וְשֶׁיְּהוּ", "מְלַמְּדִין", "אֶת", "בְּנֵיהֶן", "יְוָונִית.", "שֶׁהָיוּ", "זְקוּקִין", "לַמַּלְכוּת.", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מוּתָּר", "אָדָם", "לְלַמֵּד", "אֶת", "בִּתּוֹ", "יְוָונִית.", "מִפְּנֵי", "שֶׁהוּא", "תַכְשִׁיט", "לָהּ.", "שָׁמַע", "שִׁמְעוֹן", "בַּר", "בָּא", "וְאָמַר.", "בְּגִין", "דְּרִבִּי", "אַבָּהוּ", "בָעֵי", "מַלְפָּה", "בְנָתֵיהּ", "יְוָונִית", "הוּא", "תָלֵי", "לָהּ", "בְּרִבִּי", "יוֹחָנָן.", "שָׁמַע", "רִבִּי", "אַבָּהוּ", "וְמַר.", "יָבֹא", "עָלַי", "אִם", "לֹא", "שְׁמַעְתִּיהָ", "מִן", "רִבִּי", "יוֹחָנָן."]

def ordinaryPermission (rabbi fixed : Bool) := rabbi && fixed
def includingHousehold (house rabbi fixed : Bool) := house || ordinaryPermission rabbi fixed

def inPassage (p : Person) : Bool :=
  if p = «rabi» then decide ((words.drop 8).take 1 = ["רִבִּי"]) else
  false

theorem textualCase (r : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 0).take 12 = ["אֵין", "רוֹאִין", "בַּמִּרְאֶה", "בַשַּׁבָּת.", "אִם", "הָיְתָה", "קְבוּעָה", "בַכּוֹתֶל.", "רִבִּי", "מַתִּיר.", "וַחֲכָמִים", "אוֹסְרִין."]) ∧
    (ordinaryPermission r true ≠ ordinaryPermission r false ↔ r = true) := by
  refine ⟨by decide, ?_⟩
  cases r <;> decide

theorem consequence (h f : Bool) :
    (inPassage «rabi» = true ∧
     (words.drop 40).take 8 = ["שְׁלֹשָׁה", "דְבָרִים", "הִתִּירוּ", "לְבֵית", "רִבִּי.", "שֶׁיְּהוּ", "רוֹאִין", "בַּמִּרְאֶה."] ∧
     (words.drop 56).take 3 = ["שֶׁהָיוּ", "זְקוּקִין", "לַמַּלְכוּת."]) ∧
    (includingHousehold h true f ≠ includingHousehold h false f ↔ h = false ∧ f = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> cases f <;> decide

end Talmud.TheWallMirrorException
