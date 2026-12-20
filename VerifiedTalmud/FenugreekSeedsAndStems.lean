import VerifiedTalmud.Catalog
/-! 10:3:1–2, 10:3:4. Use the passage’s final assumption of enhancement to model contributions by nonnegative additive units. Compare the seeds-only rule with the classes for which stems also count. The text gives no numerical flavor scale. Require both gathering and cultivation for this purpose. Use twenty-five plants per bundle and Yoḥanan’s four bundles per bed. Count complete beds and additional bundles independently. -/
namespace Talmud.FenugreekSeedsAndStems
open Catalog

def paragraph1 : List String := ["משנה:", "תִּלְתָּן", "שֶׁנָּפְלָה", "לִתוֹךְ", "הַבּוֹר", "שֶׁל", "מַיִם", "בִּתְרוּמָה", "וּבְמַעֲשֵׂר", "שֵׁנִי", "אִם", "יֵשׁ", "בְּזֶרָע", "כְּדֵי", "לִיתֵּן", "טַעַם", "אֲבָל", "לֹא", "בְעֵץ.", "וּבַשְּׁבִיעִית", "וּבְכִלְאֵי", "הַכֶּרֶם", "וְהֶקְדֵּשׁ", "אִם", "יֵשׁ", "בְּזֶרֵע", "וּבְעֵץ", "כְּדֵי", "לִיתֵּן", "טַעַם.", "מִי", "שֶׁהָיוּ", "לֹו", "חֲבִילֵי", "תִלְתָּן", "שֶׁל", "כִּלְאֵי", "הַכֶּרֶם", "יִדָּלֵקוּ.", "הָיוּ", "לוֹ", "חֲבִילֵי", "תִלְתָּן", "שֶׁל", "טֵבֵל", "כּוֹתֵשׁ", "וּמְחַשֵּׁב", "כַּמָּה", "זֶרַע", "יֵשׁ", "בָּהֶן", "וּמַפְרִישׁ", "אֶת", "הַזֶּרַע", "וְאֵינוֹ", "צָרִיךְ", "לְהַפְרִישׁ", "אֶת", "הָעֵץ.", "אִם", "הִפְרִישׁ", "לֹא", "יֹאמַר", "אֶכְתּוֹשׁ", "וְאֶטּוֹל", "אֶת", "הָעֵץ", "וְאֶתֵּן", "אֶת", "הַזֶּרַע", "אֶלָּא", "נוֹתֵן", "אֶת", "הָעֵץ", "עִם", "הַזֶּרַע."]
def paragraph2 : List String := ["הלכה:", "וְאֵין", "עֵץ", "פּוֹגֵם", "וְחוֹזֵר", "וּפוֹגֵם.", "מַתְנִיתִין", "כְּמָאן", "דְּאָמַר", "נוֹתֵן", "טַעַם", "לִפְגָם", "אָסוּר.", "וַאֲפִילוּ", "כְּמָאן", "דְּאָמַר", "נוֹתֵן", "טַעַם", "לִפְגָם", "מוּתָּר", "מוֹדֵי", "הוּא", "הָכָא", "שֶׁהוּא", "אָסוּר.", "לָמָּה", "כָּל", "דָּבָר", "שֶׁנָּפְלָה", "לְתוֹכוֹ", "תִּלְתָּן", "הוּא", "מַשְׁבִּיחַ."]
def paragraph4 : List String := ["מִילְתֵיהּ", "אָמְרָה", "עַד", "שֶׁהֵן", "בַּחֲבִילוֹת", "הֵן", "נִטְבָּלוֹת.", "מֵעַתָּה", "וַאֲפִילוּ", "שִׁבֳּלִים.", "אֵין", "מַכְנִיסָן", "לְכֵן.", "וַהֲלֹא", "חַבִּיוֹת", "מַכְנִסָן", "לְכֵן.", "אֵין", "גִּידּוּלֵיהֶן", "לְכֵן.", "וְאֵלּוּ", "מַכְנִסָן", "לְכֵן", "וְגִידּוּלֵיהֶן", "לְכֵן."]
def context10s3p3 : List String := ["וְכַמָּה", "הִיא", "חֲבִילָה", "עֶשְׂרִים", "וַחֲמִשָּׁה", "זֵירִין.", "אָמַר", "רִבִּי", "יוֹחָנָן", "וְאַרְבָּעָה", "מִינְהוֹן", "מִיטָּה."]
def words : List String := paragraph1 ++ paragraph2 ++ paragraph4

abbrev taste (seeds stems need : Nat) (both : Bool) :=
  need ≤ seeds + (if both then stems else 0)
def bundled (gathered grown : Bool) := gathered && grown
def plants (beds loose : Nat) := 25 * (4 * beds + loose)

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((context10s3p3.drop 6).take 6 = ["אָמַר", "רִבִּי", "יוֹחָנָן", "וְאַרְבָּעָה", "מִינְהוֹן", "מִיטָּה."]) else
  false

theorem extraContribution (s t n : Nat) :
    ((words.drop 10).take 9 = ["אִם", "יֵשׁ", "בְּזֶרָע", "כְּדֵי", "לִיתֵּן", "טַעַם", "אֲבָל", "לֹא", "בְעֵץ."] ∧
     (words.drop 23).take 7 = ["אִם", "יֵשׁ", "בְּזֶרֵע", "וּבְעֵץ", "כְּדֵי", "לִיתֵּן", "טַעַם."] ∧
     (words.drop 102).take 7 = ["כָּל", "דָּבָר", "שֶׁנָּפְלָה", "לְתוֹכוֹ", "תִּלְתָּן", "הוּא", "מַשְׁבִּיחַ."]) ∧
    ((taste s t n true ∧ ¬taste s t n false) ↔ s < n ∧ n - s ≤ t) := by
  refine ⟨by decide, ?_⟩
  simp [taste] <;> omega

theorem bundleCount (g c : Bool) (b k : Nat) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (context10s3p3.drop 0).take 6 = ["וְכַמָּה", "הִיא", "חֲבִילָה", "עֶשְׂרִים", "וַחֲמִשָּׁה", "זֵירִין."] ∧
     (words.drop 111).take 5 = ["עַד", "שֶׁהֵן", "בַּחֲבִילוֹת", "הֵן", "נִטְבָּלוֹת."] ∧
     (words.drop 119).take 3 = ["אֵין", "מַכְנִיסָן", "לְכֵן."] ∧
     (words.drop 126).take 3 = ["אֵין", "גִּידּוּלֵיהֶן", "לְכֵן."] ∧
     (words.drop 129).take 5 = ["וְאֵלּוּ", "מַכְנִסָן", "לְכֵן", "וְגִידּוּלֵיהֶן", "לְכֵן."]) ∧
    ((bundled g c = true ↔ g = true ∧ c = true) ∧ plants b k = 100*b + 25*k) := by
  refine ⟨by decide, ?_⟩
  constructor
  · cases g <;> cases c <;> decide
  · unfold plants
    omega

end Talmud.FenugreekSeedsAndStems
