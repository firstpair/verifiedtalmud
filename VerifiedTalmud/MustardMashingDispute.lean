import VerifiedTalmud.Catalog
/-! 20:2:2–3. A true flag means the cloth is formed into a hollow. A true flag marks mashing with a utensil rather than by hand. -/
namespace Talmud.MustardMashingDispute
open Catalog

def paragraph2 : List String := ["הלכה:", "נוֹתְנִין", "מַיִם", "עַל", "גַּבֵּי", "שְׁמָרִים", "כו׳.", "רִבִּי", "בָּא", "בְשִֵׁם", "רַב", "יְהוּדָה", "בְשֵׁם", "רַב.", "וּבִלְבַד", "שֶׁלֹּא", "יַעֲשֶׂה", "אוֹתָהּ", "כְּמִין", "חֵיק.", "בְּעָיָיא", "דָא", "מִילְּתָא.", "מָהוּ", "לְכַפּוֹתָן", "וְנַעֲשִׂית", "חֵיק", "מֵאֵילֶיהָ.", "אָמַר", "רִבִּי", "מַתַּנְיָה.", "מַטֶּה", "אוֹתָהּ", "עַל", "צִידָּהּ", "וּבִלְבַד", "שֶׁלֹּא", "יַעֲשֶׂה", "בַשַּׁבָּת", "כְּשֶׁעוֹשֶׂה", "בַחוֹל."]
def paragraph3 : List String := ["כֵּינִי", "מַתְנִיתָא.", "מְפָרְדִין", "בֵּיצָה", "בִּמְסַנֶּנֶת", "שֶׁלְחַרְדָּל.", "גּוּשׁ", "שֶׁלְחַרְדָּל.", "רִבִּי", "יוֹסֵי", "בְשֵׁם", "רִבִּי", "אֶלְעָזָר.", "מְמָעֵךְ", "בְּיָד", "אֲבָל", "לֹא", "בְכֶלִי.", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "יוֹחָנָן", "בְשֵׁם", "רִבִּי", "יַנַּאי.", "מְמָעֵךְ", "בֵּין", "בְּיָד", "בֵּין", "בְּכֶלִי.", "אָמַר", "לוֹ", "רִבִּי", "יוֹחָנָן.", "וַהֲלֹא", "הַכְּלָבִים", "אֵין", "עוֹשִׂין", "אוֹתָהּ", "כֵּן.", "רִבִּי", "חִזְקִיָּה", "רִבִּי", "אַבָּהוּ", "בְשֵׁם", "רִבִּי", "יוֹחָנָן.", "מְמָעֵךְ", "בֵּין", "בְּיָד", "בֵּין", "בְּכֶלִי."]

def words : List String := paragraph2 ++ paragraph3
abbrev allowed (hollow : Bool) := !hollow
abbrev elazarMashes (vessel : Bool) := !vessel
abbrev yannaiMashes (_vessel : Bool) := true

def inPassage (p : Person) : Bool :=
  if p = «rabbi-abba» then decide ((words.drop 8).take 2 = ["בָּא", "בְשִֵׁם"]) else
  if p = «rav-yehudah-b-yechezkel» then decide ((words.drop 11).take 2 = ["יְהוּדָה", "בְשֵׁם"]) else
  if p = «rav» then decide ((words.drop 12).take 2 = ["בְשֵׁם", "רַב."]) else
  if p = «rebbi-mattaniah» then decide ((words.drop 30).take 1 = ["מַתַּנְיָה."]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 53).take 1 = ["אֶלְעָזָר."]) else
  if p = «rabbi-yaakov-b-acha» then decide ((words.drop 60).take 3 = ["יַעֲקֹב", "בַּר", "אָחָא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 64).take 2 = ["יוֹחָנָן", "בְשֵׁם"]) else
  if p = «rabbi-yannai» then decide ((words.drop 67).take 1 = ["יַנַּאי."]) else
  false

theorem textualCase (h : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 14).take 6 = ["וּבִלְבַד", "שֶׁלֹּא", "יַעֲשֶׂה", "אוֹתָהּ", "כְּמִין", "חֵיק."]) ∧
    (allowed h = true ↔ h = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (v : Bool) :
    (inPassage «rabbi-abba» = true ∧
     inPassage «rav-yehudah-b-yechezkel» = true ∧
     inPassage «rav» = true ∧
     inPassage «rebbi-mattaniah» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     inPassage «rabbi-yaakov-b-acha» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yannai» = true ∧
     (words.drop 54).take 5 = ["מְמָעֵךְ", "בְּיָד", "אֲבָל", "לֹא", "בְכֶלִי."] ∧
     (words.drop 68).take 5 = ["מְמָעֵךְ", "בֵּין", "בְּיָד", "בֵּין", "בְּכֶלִי."]) ∧
    (elazarMashes v ≠ yannaiMashes v ↔ v = true) := by
  refine ⟨by decide, ?_⟩
  cases v <;> decide

end Talmud.MustardMashingDispute
