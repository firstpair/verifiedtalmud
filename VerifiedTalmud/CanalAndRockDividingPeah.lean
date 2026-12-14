import VerifiedTalmud.Catalog
import VerifiedTalmud.CatalogAdditions
/-! 2:2:3–4. The first flag selects the baraita found in disagreement; the second says the harvester stands in the middle and reaps both banks. The first reading limits Rebbi Jehudah’s rule to one standing on one bank; the baraita reverses it. The flag says the ploughman must lift the plough over the rock; the number is the height of terraces in handbreadths. Lifting the plough divides the field, and terraces ten handbreadths high each give peah. Ḥiyya bar Ada is identified with rebbi-hiyya-b-ada by the Jerusalem Talmud spelling. -/
namespace Talmud.CanalAndRockDividingPeah
open Catalog

def paragraph3 : List String := ["הֲווֹן", "בְּעִיי", "מֵימָר", "מִן", "מַה", "דְּאָמַר", "רִבִּי", "יוּדָה", "בְּעוֹמֵד", "מִצַּד", "אֶחָד", "וְאֵינוֹ", "יָכוֹל", "לִקְצוֹר", "מִצַּד", "הַשֵּׁינִי", "אֲבָל", "אִם", "הָיָה", "עוֹמֵד", "בְּאֶמְצַע", "וְקוֹצֵר", "מִיכַּן", "וּמִיכַּן", "אֵינוֹ", "מַפְסִיק.", "אַשְׁכָּח", "תַּנִּי", "וּפְלִיג", "הָיָה", "עוֹמֵד", "בְּאֶמְצַע", "וְקוֹצֵר", "מִיכַּן", "וּמִיכַּן", "מַפְסִיק", "מִצַּד", "אֶחָד", "אֵינוֹ", "מַפְסִיק."]
def paragraph4 : List String := ["חִיָיא", "בַּר", "אָדָא", "בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "הָיָה", "שָׁם", "סֶלַע", "עַל", "פְּנֵי", "כָּל", "שָׂדֵהוּ", "אִם", "עוֹקֵר", "הוּא", "אֶת", "הַמַּחֲרֵישָׁה", "מִצַּד", "זֶה", "וְנוֹתְנוֹ", "מִצַּד", "זֶה", "מַפְסִיק.", "מִצַּד", "אַחֵֵר", "אֵינוֹ", "מַפְסִיק.", "וְהָתַנִּי", "מַדְרֵיגוֹת", "שֶׁהֵן", "גְּבוֹהוֹת", "עֲשָׂרָה", "טְפָחִים", "נוֹתֵן", "פֵּיאָה", "מִכָּל", "אֶחֶֶד", "וְאֶחָד.", "פָּחוֹת", "מִיכֵּן", "נוֹתֵן", "מֵאֶחָד", "עַל", "הַכֹּל.", "וּפָחוֹת", "מִיכֵּן", "אֵינוֹ", "עוֹקֵר", "אֶת", "הַמַּחֲרֵישָׁה", "מִצַּד", "זֶה", "וְנוֹתְנָהּ", "בְּצַד", "זֶה.", "אֲפִילוּ", "פָּחוֹת", "מִיּכֵן", "עוֹקֵר", "הוּא.", "לָא", "אֲתִינָן", "מִיתְנֵי", "עֲשָׂרָה", "אֶלָּא", "בְגִין", "סוֹפָהּ", "שֶׁאִם", "הָיוּ", "רָאשֵׁי", "מַדְרֵיגוֹת", "מְעוּרָבִין", "שֶׁהוּא", "נוֹתֵן", "מֵאֶחָד", "עַל", "הַכֹּל."]

def words : List String := paragraph3 ++ paragraph4
abbrev canalDivides (baraitaVersion standsInMiddle : Bool) : Bool := if baraitaVersion then standsInMiddle else !standsInMiddle
abbrev rockDivides (liftsPlough : Bool) (terraceHandbreadths : Nat) : Bool := liftsPlough || 10 ≤ terraceHandbreadths

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yehudah-b-ilai» then decide ((words.drop 4).take 4 = ["מַה", "דְּאָמַר", "רִבִּי", "יוּדָה"]) else
  if p = «rebbi-hiyya-b-ada» then decide ((words.drop 40).take 4 = ["חִיָיא", "בַּר", "אָדָא", "בְשֵׁם"]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 43).take 5 = ["בְשֵׁם", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase (m : Bool) :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rebbi-hiyya-b-ada» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 16).take 10 = ["אֲבָל", "אִם", "הָיָה", "עוֹמֵד", "בְּאֶמְצַע", "וְקוֹצֵר", "מִיכַּן", "וּמִיכַּן", "אֵינוֹ", "מַפְסִיק."]) ∧
    (canalDivides false m = !m ∧ canalDivides true m = m) := by
  refine ⟨by decide, ?_⟩
  cases m <;> decide

theorem consequence  :
    (inPassage «rabbi-yehudah-b-ilai» = true ∧
     inPassage «rebbi-hiyya-b-ada» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 55).take 11 = ["אִם", "עוֹקֵר", "הוּא", "אֶת", "הַמַּחֲרֵישָׁה", "מִצַּד", "זֶה", "וְנוֹתְנוֹ", "מִצַּד", "זֶה", "מַפְסִיק."]) ∧
    (rockDivides true 0 = true ∧ rockDivides false 10 = true ∧ rockDivides false 9 = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.CanalAndRockDividingPeah
