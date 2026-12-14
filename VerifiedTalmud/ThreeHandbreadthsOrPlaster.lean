import VerifiedTalmud.Catalog
/-! 2:1:1–2. The numbers are the plaster applied and the distance in handbreadths. Without plaster he must keep three handbreadths away. The first flag says the rocks heat the wall, the second that they loosen the soil. Rebbi Yose says they do not heat but loosen the soil, which is enough. This Amoraic Rebbi Yose is taken as Rebbi Yose bar Zevida, which is assumed. -/
namespace Talmud.ThreeHandbreadthsOrPlaster
open Catalog

def paragraph1 : List String := ["משנה:", "לֹא", "יַחֲפּוֹר", "אָדָם", "בּוֹר", "סָמוּךְ", "לְבוֹרוֹ", "שֶׁל", "חֲבֵירוֹ", "וְלֹא", "שִׁיחַ", "וְלֹא", "מְעָרָה", "וְלֹא", "אַמַּת", "הַמַּיִם", "וְלֹא", "נִבְרֶכֶת", "הַכּוֹבְסִין", "אֶלָּא", "אִם", "כֵּן", "הִרְחִיק", "מִכּוֹתֶל", "חֲבֵירוֹ", "ג̇", "טְפָחִים", "וְסָד", "בְּסִיד.", "מַרְחִיקִין", "אֶת", "הַגֶּפֶת", "וְאֶת", "הַזֶּבֶל", "וְאֶת", "הַמֶּלַח", "וְאֶת", "הַסִּיד", "וְאֶת", "הַסְּלָעִים", "מִכּוֹתְלוֹ", "שֶׁל", "חֲבֵירוֹ", "ג̇", "טְפָחִים", "אוֹ", "סָד", "בְּסִיד.", "מַרְחִיקִין", "אֶת", "הַזְּרָעִים", "וְאֶת", "הַמַּחֲרֵישָׁה", "וְאֶת", "מֵי", "רַגְלַיִם", "מִן", "הַכּוֹתֶל", "ג̇", "טְפָחִים.", "מַרְחִיקִין", "אֶת", "הָרֵחַיִם", "ג̇", "מִן", "הַשֶּׁכֶב", "שֶׁהֵן", "אַרְבָּעָה", "מִן", "הָרֶכֶב", "וְאֶת", "הַתַּנּוּר", "ג̇", "מִן", "הַכִּלְיָיא", "שֶׁהֵן", "אַרְבָּעָה", "מַן", "הַשָּׂפָה."]
def paragraph2 : List String := ["הלכה:", "לֹא", "יַחֲפּוֹר", "אָדָם", "בּוֹר", "כול׳.", "כֵּינִי", "מַתְנִיתָא", "לֹא", "יַחֲפּוֹר", "אָדָם", "בּוֹר", "סָמוּךְ", "לְכוֹתֶל", "בּוֹרוֹ", "שֶׁל", "חֲבֵירוֹ.", "וְלֹא", "שִׁיחַ", "וְלֹא", "מְעָרָה", "וְלֹא", "אַמַּת", "הַמַּיִם", "וְלֹא", "נִבְרֶכֶת", "שֶׁל", "כּוֹבְסִין", "אֶלָּא", "אִם", "כֵּן", "הִרְחִיק", "מִן", "כּוֹתְלוֹ", "שֶׁל", "חֲבֵירוֹ", "שְּׁלֹשָּׁה", "טְפָחִים", "וְסָד", "בְּסִיד.", "אִם", "סָד", "בְּסִיד", "כָּל", "שֶׁהוּא.", "אִם", "לֹא", "סָד", "בְּסִיד", "שְׁלֹשָּׁה", "טְפָחִים.", "מֵהָדָא.", "מַרְחִיקִין", "הַגֶּפֶת", "וְהַזֶּבֶל", "וְהַמֶּלַח", "וְהַסִּיד", "וְהַסְּלָעִים", "מִכּוֹתֶל", "חֲבֵירוֹ", "ג̇", "טְפָחִים", "אוֹ", "סָד", "בְּסִיד.", "הָכָא", "אַתָּ", "מַר.", "מִפְּנֵי", "שֶׁהַסְּלָעִין", "מַרְתִּיחִין.", "וָכָא", "אַתָּ", "מַר.", "אֵין", "מַרְתִּיחִין.", "אָמַר", "רִבִּי", "יוֹסֵי.", "כָּאן", "וְכָאן", "אֵין", "הַסְּלָעִים", "מַרְתִּיחִין.", "אֶלָּא", "מִפְּנֵי", "שֶׁעוֹשִׂין", "עָפָר", "תּוֹחֵחַ", "וּמַלְקִין", "אֶת", "אַרְצוֹת", "הַכּוֹתֶל."]

def words : List String := paragraph1 ++ paragraph2
abbrev distanceOk (plaster d : Nat) : Prop := 0 < plaster ∨ 3 ≤ d
abbrev rocksHarm (heat crumble : Bool) := heat || crumble

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-zevida» then decide ((words.drop 155).take 3 = ["אָמַר", "רִבִּי", "יוֹסֵי."]) else
  false

theorem textualCase (p d : Nat) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 19).take 8 = ["אֶלָּא", "אִם", "כֵּן", "הִרְחִיק", "מִכּוֹתֶל", "חֲבֵירוֹ", "ג̇", "טְפָחִים"]) ∧
    (p = 0 → d = 2 → ¬ distanceOk p d) := by
  refine ⟨by decide, ?_⟩
  unfold distanceOk
  omega

theorem consequence (h : Bool) :
    (inPassage «rabbi-yose-b-zevida» = true ∧
     (words.drop 163).take 5 = ["אֶלָּא", "מִפְּנֵי", "שֶׁעוֹשִׂין", "עָפָר", "תּוֹחֵחַ"]) ∧
    (rocksHarm h true = true) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.ThreeHandbreadthsOrPlaster
