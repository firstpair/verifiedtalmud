import VerifiedTalmud.Catalog
/-! 2:1:18. The same phrase for public ceremony occurs three times, spanning the priestly division of labor and the repeated entry. All three appeals to ceremony come before Shimon ben Lakish’s appeal to Scripture. The final reply follows his objection. -/
namespace Talmud.IncenseTwoEntriesReasons
open Catalog

def words : List String := ["אָמַר", "רִבִּי", "יוֹחָנָן.", "כְּדֵי", "לַעֲשׂוֹת", "פּוֹמְפֵּי", "לַדָּבָר.", "אָמַר", "רִבִּי.", "וַהֲלֹא", "כֹּהֵן", "הַמְדַשֵּׁן", "אֶת", "הַמִּזְבֵּחַ", "הַפְּנִימִי", "יָכוֹל", "הוּא", "לְדַשֵּׁן", "אֶת", "הַמְּנוֹרָה.", "אֶלָּא", "לַעֲשׂוֹת", "פּוֹמְפֵּי", "לַדָּבָר.", "תַּמָּן", "תַּנִּינָן.", "הִנִּיחַ", "הַכּוּז", "עַל", "מַעֲלָה", "שְׁנִיָיה", "וְיָצָא.", "וְנָטַל", "אֶת", "הַכּוּז", "מִמַּעֲלָה", "שְׁנִיָיה", "וְיָצָא.", "אָמַר", "רִבִּי", "יוֹחָנָן.", "וְלָמָּה", "הָיָה", "נִכְנָס", "לִקְטֹרֶת", "שְׁנֵי", "פְעָמִים.", "אֶלָּא", "כְּדֵי", "לַעֲשׂוֹת", "פּוֹמְפֵּי", "לַדָּבָר.", "רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "אָמַר.", "דְּבַר", "תּוֹרָה", "הוּא.", "בַּבּוֹקֶר", "בַּבּוֹקֶר", "בְּהֵטִיבוֹ", "אֶת", "הַנֵּירוֹת", "יַקְטִירֶינָּה.", "מָה", "עֲבַד", "לָהּ", "רִבִּי", "יוֹחָנָן.", "עוֹבֵר", "לְהֵטִיב", "וּמַקְטִיר."]

def letters (s : String) := s.toList.filter fun c => decide (1488 ≤ c.toNat ∧ c.toNat ≤ 1514)
def formula := ((words.drop 5).take 2).map letters
def hits := (List.range words.length).filter fun i => i+formula.length ≤ words.length && letters (words[i]?.getD "") == formula.headD [] && ((words.drop i).take formula.length).map letters == formula


def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 1).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabi» then decide ((words.drop 7).take 2 = ["אָמַר", "רִבִּי."]) else
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 52).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  false

theorem textualCase  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 3).take 4 = ["כְּדֵי", "לַעֲשׂוֹת", "פּוֹמְפֵּי", "לַדָּבָר."] ∧
     (words.drop 20).take 4 = ["אֶלָּא", "לַעֲשׂוֹת", "פּוֹמְפֵּי", "לַדָּבָר."] ∧
     (words.drop 47).take 5 = ["אֶלָּא", "כְּדֵי", "לַעֲשׂוֹת", "פּוֹמְפֵּי", "לַדָּבָר."]) ∧
    (hits.length = 3) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabi» = true ∧
     inPassage «rabbi-shimon-b-lakish» = true ∧
     (words.drop 41).take 6 = ["וְלָמָּה", "הָיָה", "נִכְנָס", "לִקְטֹרֶת", "שְׁנֵי", "פְעָמִים."] ∧
     (words.drop 57).take 3 = ["דְּבַר", "תּוֹרָה", "הוּא."] ∧
     (words.drop 71).take 3 = ["עוֹבֵר", "לְהֵטִיב", "וּמַקְטִיר."]) ∧
    (hits.all (· < 57) = true ∧ 57 < (71 : Nat)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.IncenseTwoEntriesReasons
