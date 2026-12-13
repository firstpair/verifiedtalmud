import VerifiedTalmud.Catalog
/-! 11:2:2–3. Compare a tenth assessed on dates alone with a tenth assessed on dates and honey. For commensurable units and rounding down, inclusion of the honey changes the count exactly when its quantity plus the remainder on the dates reaches ten. This rounding convention is illustrative. In the whole-unit model the combined assessment exceeds the sum of the separate assessments by at most one. It exceeds it precisely when the two remainders together reach ten. -/
namespace Talmud.NathanAndTheDatesAndTheirHoney
open Catalog

def paragraph2 : List String := ["הלכה:", "הֲווֹן", "בָּעֵיי", "מֵימַר", "מַה", "פְלִיגִין", "בְּחוֹמֶשׁ", "אֲבָל", "בְקֶרֶן", "אַף", "רִבִּי", "יְהוֹשֻׁעַ", "מוֹדֵי.", "מַה", "פְלִיגִין", "לְשֶׁעָבַר", "הָא", "בַתְּחִילָּה", "אַף", "רִבִּי", "יוֹשׁוּעַ", "מוֹדֵה.", "וְתַנִּינָן", "דְּבַשׁ", "תְּמָרִים", "רִבִּי", "לִיעֶזֶר", "מְחַיֵיב", "בְּמַעְשְׂרוֹת", "וְרִבִּי", "יְהוֹשֻׁעַ", "פּוֹטֵר.", "כָּאן", "שֶׁזָּבוּ", "מִשֶּׁנִּטְבְּלוּ.", "וְכָאן", "שֶׁזָּבוּ", "עַד", "שֶׁלֹּא", "נִטְבְּלוּ."]
def paragraph3 : List String := ["מוֹדֵי", "רִבִּי", "לִיעֶזֶר", "שֶׁאִם", "עִישֵּׂר", "עַל", "הַתְּמָרִים", "אֲפִילוּ", "בְּאִיסְפָּמִיָּא", "דִּבְשָׁן", "מוּתָּר.", "מִילְתֵיהּ", "אָמְרָה", "שֶׁהוּא", "מְעַשֵּׂר", "מִן", "הַתְּמָרִים", "עַל", "הַדְּבָשׁ", "לְפִי", "תְּמָרִים.", "רִבִּי", "לִיעֶזֶר", "מְחַיֵיב", "בְּמַעְשְׂרוֹת.", "תַּנֵּי", "רִבִּי", "נָתָן", "אוֹמֵר", "לֹא", "שֶׁרִבִּי", "לִיעֶזֶר", "מְחַיֵיב", "בְּמַעְשְׂרוֹת", "אֶלָּא", "שֶׁרִבִּי", "לִיעֶזֶר", "אוֹמֵר", "שֶׁלֹּא", "יֹאכַל", "מִן", "הַתְּמָרִים", "עַד", "שֶׁיְּעַשֵּׂר", "עַל", "הַדְּבָשׁ.", "מִילְתֵיהּ", "אָמַר", "שֶׁהוּא", "מְעַשֵּׂר", "מִן", "הַתְּמָרִים", "עַל", "הַדְּבָשׁ", "לְפִי", "דְבָשׁ", "וּלְפִי", "תְּמָרִים."]

def words : List String := paragraph2 ++ paragraph3
def due (dates syrup : Nat) := (dates+syrup)/10

def inPassage (p : Person) : Bool :=
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 25).take 2 = ["רִבִּי", "לִיעֶזֶר"]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 10).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «rabbi-natan-habavli» then decide ((words.drop 66).take 2 = ["רִבִּי", "נָתָן"]) else
  false

theorem textualCase (d h : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 59).take 2 = ["לְפִי", "תְּמָרִים."] ∧
     (words.drop 94).take 4 = ["לְפִי", "דְבָשׁ", "וּלְפִי", "תְּמָרִים."]) ∧
    (due d h ≠ due d 0 ↔ 10 ≤ d%10+h) := by
  refine ⟨by decide, ?_⟩
  unfold due; omega

theorem consequence (d h : Nat) :
    (inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «rabbi-natan-habavli» = true ∧
     (words.drop 43).take 4 = ["שֶׁאִם", "עִישֵּׂר", "עַל", "הַתְּמָרִים"] ∧
     (words.drop 82).take 4 = ["עַד", "שֶׁיְּעַשֵּׂר", "עַל", "הַדְּבָשׁ."] ∧
     (words.drop 94).take 4 = ["לְפִי", "דְבָשׁ", "וּלְפִי", "תְּמָרִים."]) ∧
    (due d h ≤ due d 0 + due 0 h + 1 ∧ (due d 0 + due 0 h < due d h ↔ 10 ≤ d%10+h%10)) := by
  refine ⟨by decide, ?_⟩
  unfold due; omega

end Talmud.NathanAndTheDatesAndTheirHoney
