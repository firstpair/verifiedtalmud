import VerifiedTalmud.Catalog
/-! 9:11:5–7. Widths are whole units. The ring holds when the neck is no wider than the bottom and no narrower than the top. Count the hammer and the inquiry about demai. -/
namespace Talmud.RingsForTheCalf
open Catalog

def paragraph5 : List String := ["אֶת", "הַמְּעוֹרְרִין.", "אוֹתָן", "שֶׁהָיוּ", "אוֹמְְרִים", "עוּרָה", "לָמָּה", "תִישַׁן", "יי", "וגו׳.", "וְכִי", "יֵשׁ", "שֵׁינָה", "לִפְנֵי", "הַמָּקוֹם.", "וַהֲלֹא", "כְּבָר", "נֶאֱמַר", "הִנֵּה", "לֹא", "יָנוּם", "וְלֹא", "יִישָׁן", "שׁוֹמֵר", "יִשְׂרָאֵל.", "מָה", "תַלְמוּד", "לוֹמַר", "וַיִּקַץ", "כְּיָשֵׁן", "יי.", "אֶלָּא", "כִבְיָכוֹל", "כְּאִילּוּ", "יֵשׁ", "לְפָנָיו", "שֵׁינָה", "בְּשָׁעָה", "שֶׁיִּשְׂרָאֵל", "בְּצָרָה", "וְאוּמּוֹת", "הָעוֹלָם", "בִּרְוָוחָה.", "וְכֵן", "הוּא", "אוֹמֵר", "וּבְהַמְּרוֹתָם", "תָלַן", "עֵינִי."]
def paragraph6 : List String := ["אֶת", "הַנּוֹקְפִים.", "אוֹתָן", "שֶׁהָיוּ", "מַכִּין", "עַל", "גַּבֵּי", "הָעֶגֶל", "בֵּין", "קַרְנָיו.", "אָמַר", "לָהֶן", "יוֹחָנָן", "כֹּהֶן", "גָּדוֹל", "עַד", "מָתַי", "אַתֶּם", "מַאֲכִילִין", "אֶת", "הַמִּזְבֵּחַ", "נְבֵילוֹת.", "וְעָמַד", "וְעָשָׂה", "לָהֶן", "טַבָּעוֹת.", "אָמַר", "רִבִּי", "בָּא", "בְשֵׁם", "רִבִּי", "יוֹחָנָן", "טַבָּעוֹת", "עָשָׂה", "לָהֶן.", "רְחָבוֹת", "מִלְּמַטָּן", "וְצָרוֹת", "מִלְּמַעֲלָן."]
def paragraph7 : List String := ["עַד", "יָמָיו", "הָיָה", "פַּטִּישׁ", "מַכֶּה", "בִירוּשָׁלֵם", "עַד", "תְּחִילַּת", "יָמָיו.", "וּבְיָמָיו", "אֵין", "אָדָם", "צָרִיךְ", "לִשְׁאוֹל", "עַל", "הַדְּמַאי", "שֶׁהֶעֱמִיד", "זוּגוֹת."]

def words : List String := paragraph5 ++ paragraph6 ++ paragraph7
abbrev holds (below above neck : Nat) := decide (above ≤ neck ∧ neck ≤ below)

def inPassage (p : Person) : Bool :=
  if p = «yochanan-the-high-priest» then decide ((words.drop 61).take 3 = ["יוֹחָנָן", "כֹּהֶן", "גָּדוֹל"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 78).take 3 = ["בְשֵׁם", "רִבִּי", "יוֹחָנָן"]) else
  false

theorem textualCase  :
    (inPassage «yochanan-the-high-priest» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 81).take 7 = ["טַבָּעוֹת", "עָשָׂה", "לָהֶן.", "רְחָבוֹת", "מִלְּמַטָּן", "וְצָרוֹת", "מִלְּמַעֲלָן."]) ∧
    (holds 5 3 4 = true) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (h d : Nat) :
    (inPassage «yochanan-the-high-priest» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 88).take 6 = ["עַד", "יָמָיו", "הָיָה", "פַּטִּישׁ", "מַכֶּה", "בִירוּשָׁלֵם"]) ∧
    (h = 1 → d = 1 → h + d = 2) := by
  refine ⟨by decide, ?_⟩
  omega

end Talmud.RingsForTheCalf
