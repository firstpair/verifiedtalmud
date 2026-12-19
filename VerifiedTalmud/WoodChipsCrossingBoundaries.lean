import VerifiedTalmud.Catalog
/-! 3:8:1. The enumerated routes include both directions between private and public, and also a chip passing from one private domain into another. Absence from the list denotes silence here. No boundary was crossed there. In the first reconciliation of Rabbi Yosei ben Ḥanina with Rabbi Ḥiyya the splitter’s having seen the worker matters. Leave the subsequent issue of permission to enter aside. -/
namespace Talmud.WoodChipsCrossingBoundaries
open Catalog

def words : List String := ["משנה:", "הַמְבַקֵּעַ", "בִּרְשׁוּת", "הַיָּחִיד", "וְהִזִּיק", "בִּרְשׁוּת", "הָרַבִּים", "בִּרְשׁוּת", "הָרַבִּים", "וְהִזִּיק", "בִּרְשׁוּת", "הַיָּחִיד", "בִּרְשׁוּת", "הַיָּחִיד", "וְהִזִּיק", "בִּרְשׁוּת", "הַיָּחִיד", "אַחֵר", "חַיָיב."]

def context3s8p2 : List String := ["הלכה:", "הַמְבַקֵּעַ", "בִּרְשׁוּת", "הַיָּחִיד", "כול׳.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה.", "הָיָה", "עוֹמֵד", "וּמְבַקֵּעַ", "עֵצִים", "בַּחֲצֵירוֹ", "וְנִכְנַס", "פּוֹעֵל", "לִתְבוֹעַ", "שְׂכָרוֹ", "וְנִתְּזָה", "הַבְּקַעַת", "וְהִזִּיקַתּוּ", "חַיָיב.", "וְאִם", "מֵת", "אֵינוֹ", "גוֹלֶה.", "וְהָתַנֵּי", "רִבִּי", "חִיָיה.", "פָּטוּר.", "לֹא", "פְלִיגֵי.", "מַה", "דָמַר", "רִבִּי", "יוֹסֵי.", "בְּשֶׁרָאָהוּ.", "וּמַה", "דָמַר", "רִבִּי", "חִיָיה.", "בְּשֶׁלֹּא", "רָאָהוּ", "אִם", "בְּשֶׁלֹּא", "רָאָהוּ", "כֵּיוָן", "שֶׁאָמַר", "לוֹ", "הִיכָּנֵס", "חַיָיב.", "וְהָתַנֵּי", "רִבִּי", "חִיָיה.", "פָּטוּר.", "כֵּיוָן", "שֶׁאָמַר", "לוֹ", "הִכָּנֵס", "צָרִיךְ", "לִשְׁמוֹר", "עַצְמוֹ.", "וְאִית", "דְּבָעֵי", "מֵימַר.", "כֵּיוָן", "שֶׁאָמַר", "לוֹ", "הִיכָּנֵס", "נַעֲשִׂית", "כְּחָצֵר", "הַשּׁוּתָפִין.", "דָּמַר", "רִבִּי", "יוֹחָנָן", "בְּשֵׁם", "רִבִּי", "יַנַּאי", "הַשּׁוּתָפִין", "קוֹנִין", "זֶה", "מִזֶּה", "בֶּחָצֵר", "וְחַיָיבִין", "זֶה", "בְנִיזְקֵי", "זֶה", "וְזֶה", "בְנִיזְקֵי", "זֶה.", "וְלֹא", "כֵן", "אָמַר", "רַב.", "בִּמְמַלָּא", "כָּל", "רְשׁוּת", "הָרַבִּים.", "וְזוֹ", "מְמַלָּא", "כָּל", "רְשׁוּת", "הָרַבִּים.", "אָמְרֵי.", "מִכֵּיוָן", "שֶׁדַּרְכּוֹ", "לְהַלֵּךְ", "בְּחָצֵר", "כְּמִי", "שֶׁהוּא", "מְמַלֵּא", "כָּל", "הֶחָצֵר."]
inductive Domain where
  | street | own | other
  deriving DecidableEq
def enumerated (s d : Domain) :=
  (s == .own && (d == .street || d == .other)) || (s == .street && d == .own)
def visitor (seen : Bool) := seen
def inPassage (p : Person) : Bool :=
  if p = «rabbi-yose-b-chanina» then decide ((context3s8p2.drop 6).take 4 = ["רִבִּי", "יוֹסֵי", "בֶּן", "חֲנִינָה."]) else
  if p = «rabbi-chiyya» then decide ((context3s8p2.drop 28).take 2 = ["רִבִּי", "חִיָיה."]) else
  false

theorem textualCase  :
    ((words.drop 1).take 6 = ["הַמְבַקֵּעַ", "בִּרְשׁוּת", "הַיָּחִיד", "וְהִזִּיק", "בִּרְשׁוּת", "הָרַבִּים"] ∧
     (words.drop 7).take 5 = ["בִּרְשׁוּת", "הָרַבִּים", "וְהִזִּיק", "בִּרְשׁוּת", "הַיָּחִיד"] ∧
     (words.drop 12).take 7 = ["בִּרְשׁוּת", "הַיָּחִיד", "וְהִזִּיק", "בִּרְשׁוּת", "הַיָּחִיד", "אַחֵר", "חַיָיב."]) ∧
    (enumerated .own .street = true ∧ enumerated .street .own = true ∧ enumerated .own .other = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (seen : Bool) :
    (inPassage «rabbi-yose-b-chanina» = true ∧
     inPassage «rabbi-chiyya» = true ∧
     (words.drop 12).take 7 = ["בִּרְשׁוּת", "הַיָּחִיד", "וְהִזִּיק", "בִּרְשׁוּת", "הַיָּחִיד", "אַחֵר", "חַיָיב."]) ∧
    (((context3s8p2.drop 33).take 5 = ["מַה", "דָמַר", "רִבִּי", "יוֹסֵי.", "בְּשֶׁרָאָהוּ."]) ∧ (enumerated .own .own = false ∧ visitor seen ≠ visitor (!seen))) := by
  refine ⟨by decide, ?_⟩
  refine ⟨by decide, ?_⟩
  cases seen <;> decide

end Talmud.WoodChipsCrossingBoundaries
