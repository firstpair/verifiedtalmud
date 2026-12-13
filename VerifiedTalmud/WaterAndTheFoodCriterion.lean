import VerifiedTalmud.Catalog
/-! 3:2:6. For the question posed by Reish Lakish, the proposed water and food grounds differ only when exactly one holds. Moving from the water test to the food test can add a case exactly where food impurity is present without water preparation. -/
namespace Talmud.WaterAndTheFoodCriterion
open Catalog

def words : List String := ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ", "בָּעֵי.", "צְרִיד", "שֶׁלְמְנָחוֹת", "מָהוּ", "שֶׁיֵּעָשֶׂה", "מִינְיָין.", "הָתִיב", "רִבִּי", "לָעְזָר.", "וְהָכְתִיב", "מִכָּל", "הָאוֹכֶל", "אֲשֶׁר", "יֵאָכֵל", "אֲשֶׁר", "יָבֹא", "עָלָיו", "מַיִם", "יִטְמָא.", "אֶת", "שֶׁטּוּמְאָתוֹ", "עַל", "יְדֵי", "מַיִם", "עוֹשֶׂה", "מִינְיָין.", "אֶת", "שֶׁאֵין", "טוּמְאָתוֹ", "עַל", "יְדֵי", "מַיִם", "אֵינוֹ", "עוֹשֶׂה", "מִינְיָין.", "הָתִיב", "רִבִּי", "יוֹסֵי.", "הֶרֵי", "נִבְלַת", "עוֹף", "הַטָּהוֹר", "הֲרֵי", "הִיא", "מְטַמָּא", "טוּמְאַת", "אוֹכְלִים", "בְּלֹא", "הֶכְשֵׁר", "וּבְלֹא", "טוּמְאָה.", "מִפְּנֵי", "שֶׁסּוֹפָהּ", "לְטַמְּאוֹת", "טוּמְאָה", "חֲמוּרָה.", "מַאי", "כְדוֹן.", "מִכָּל", "הָאוֹכֶל", "אֲשֶׁר", "יֵאָכֵל.", "אֶת", "שֶׁטּוּמְאָתוֹ", "מִשֵּׁם", "אוֹכֶל", "עוֹשֶׂה", "מִינְיָין.", "וְאֶת", "שֶׁאֵין", "טוּמְאָתוֹ", "מִשֵּׁם", "אוֹכֶל", "אֵינוֹ", "עוֹשֶׂה", "מִינְיָין."]

def degree (food water useFood : Bool) := if useFood then food else water

def inPassage (p : Person) : Bool :=
  if p = «rabbi-shimon-b-lakish» then decide ((words.drop 0).take 4 = ["רִבִּי", "שִׁמְעוֹן", "בֶּן", "לָקִישׁ"]) else
  if p = «rabbi-elazar-b-pedat» then decide ((words.drop 11).take 2 = ["רִבִּי", "לָעְזָר."]) else
  false

theorem textualCase (f w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 23).take 7 = ["אֶת", "שֶׁטּוּמְאָתוֹ", "עַל", "יְדֵי", "מַיִם", "עוֹשֶׂה", "מִינְיָין."] ∧
     (words.drop 66).take 6 = ["אֶת", "שֶׁטּוּמְאָתוֹ", "מִשֵּׁם", "אוֹכֶל", "עוֹשֶׂה", "מִינְיָין."]) ∧
    (degree f w true ≠ degree f w false ↔ (f = true ∧ w = false) ∨ (w = true ∧ f = false)) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

theorem consequence (f w : Bool) :
    (inPassage «rabbi-shimon-b-lakish» = true ∧
     inPassage «rabbi-elazar-b-pedat» = true ∧
     (words.drop 48).take 7 = ["מְטַמָּא", "טוּמְאַת", "אוֹכְלִים", "בְּלֹא", "הֶכְשֵׁר", "וּבְלֹא", "טוּמְאָה."] ∧
     (words.drop 72).take 8 = ["וְאֶת", "שֶׁאֵין", "טוּמְאָתוֹ", "מִשֵּׁם", "אוֹכֶל", "אֵינוֹ", "עוֹשֶׂה", "מִינְיָין."]) ∧
    ((degree f w true = true ∧ degree f w false = false) ↔ f = true ∧ w = false) := by
  refine ⟨by decide, ?_⟩
  cases f <;> cases w <;> decide

end Talmud.WaterAndTheFoodCriterion
