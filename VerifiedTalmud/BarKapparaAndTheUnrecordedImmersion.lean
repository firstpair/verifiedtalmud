import VerifiedTalmud.Catalog
/-! 3:12:10. Separate the requirement of immersion from a presumption that another immersion took place. If the first condition is satisfied and no specific immersion is recorded, accepting the alternative evidence is necessary and sufficient for agreement with the positive ruling. In the two-condition model the presumption changes an outcome only when the first requirement holds and explicit evidence for the second is missing. This compares the stated lines of reasoning. -/
namespace Talmud.BarKapparaAndTheUnrecordedImmersion
open Catalog

def words : List String := ["רִבִּי", "חִיָיה", "בַּר", "בָּא", "אֲזַל", "לְצוֹר.", "אָתָא", "לְגַבֵּי", "רִבִּי", "יוֹחָנָן.", "אָמַר", "לֵיהּ.", "מַה", "מַעֲשֶׂה", "בָא", "לְיָדֶיךָ.", "אָמַר", "לֵיהּ.", "גֵּר", "שֶׁמָּל", "וְלֹא", "טָבַל.", "אָמַר", "לֵיהּ.", "וְלָמָּה", "לֹא", "פַגַעְתָּה", "בֵּיהּ.", "אָמַר", "לֵיהּ", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "אַרְפֵי", "לֵיהּ.", "יְאוּת", "עֲבַד", "דְּלָא", "פְגַע", "בֵּיהּ.", "מִחְלְפָה", "שׁיטָּתֵיהּ", "דְּרִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי.", "תַּמָּן", "רִבִּי", "יַעֲקֹב", "בַּר", "אָחָא", "רִבִּי", "שִׁמְעוֹן", "בַּר", "בָּא", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "בְשֵׁם", "רִבִּי", "גִמְלִיאֵל", "בְּרִבִּי.", "הַוְולָד", "אֵינוֹ", "לֹא", "כָשֵׁר", "וְלֹא", "פַסוּל", "אֶלָּא", "מְזוּהָם.", "וְהָכָא", "הוּא", "אָמַר", "הָכֵין.", "וְלֹא", "כֵן", "תַּנֵּי.", "גֵּר", "שֶׁמָּל", "וְלֹא", "טָבַל", "טָבַל", "וְלֹא", "מָל", "הַכֹּל", "הוֹלֵךְ", "אַחַר", "הַמִּילָה.", "דִּבְרֵי", "רִבִּי", "אֱלִיעֶזֶר.", "רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "אַף", "הַטְּבִילָה", "מְעַכֶּבֶת.", "אֶלָּא", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "כְּהָדָא", "דְתַנֵּי", "בַּר", "קַפָּרָא.", "דְתַנֵּי", "בַּר", "קַפָּרָא.", "גֵּר", "שֶׁמָּל", "וְלֹא", "טָבַל", "הֲרֵי", "זֶה", "כָשֵׁר.", "שֶׁאֵין", "גֵּר", "שֶׁלֹּא", "טָבַל", "לְקֵירוּיוֹ.", "וְקַשְׁיָא.", "עָלַת", "לוֹ", "טוּמְאָה", "קַלָּה", "מִטּוּמְאָה", "חֲמוּרָה.", "אָמַר", "רִבִּי", "יוֹסֵי", "בֵּירִבִּי", "בּוּן.", "כֵּיוָן", "שֶׁזּוֹ", "וָזוֹ", "לְשׁוּם", "קְדוּשַּׁת", "יִשְׂרָאֵל", "עָלַת", "לוֹ."]

def evidence (explicit presumed : Bool) := explicit || presumed
def strict (first explicit presumed : Bool) := first && evidence explicit presumed

def inPassage (p : Person) : Bool :=
  if p = «rabbi-chiyya-b-abba» then decide ((words.drop 0).take 4 = ["רִבִּי", "חִיָיה", "בַּר", "בָּא"]) else
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 8).take 2 = ["רִבִּי", "יוֹחָנָן."]) else
  if p = «rabbi-yehoshua-b-levi» then decide ((words.drop 30).take 4 = ["רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי."]) else
  if p = «rabbi-eliezer-b-hyrcanus» then decide ((words.drop 91).take 2 = ["רִבִּי", "אֱלִיעֶזֶר."]) else
  if p = «rabbi-yehoshua-b-hananyah» then decide ((words.drop 30).take 2 = ["רִבִּי", "יְהוֹשֻׁעַ"]) else
  if p = «bar-kappara» then decide ((words.drop 106).take 2 = ["בַּר", "קַפָּרָא."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 93).take 6 = ["רִבִּי", "יְהוֹשֻׁעַ", "אוֹמֵר.", "אַף", "הַטְּבִילָה", "מְעַכֶּבֶת."] ∧
     (words.drop 111).take 7 = ["גֵּר", "שֶׁמָּל", "וְלֹא", "טָבַל", "הֲרֵי", "זֶה", "כָשֵׁר."] ∧
     (words.drop 118).take 5 = ["שֶׁאֵין", "גֵּר", "שֶׁלֹּא", "טָבַל", "לְקֵירוּיוֹ."]) ∧
    (strict true false p = true ↔ p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence (c e : Bool) :
    (inPassage «rabbi-chiyya-b-abba» = true ∧
     inPassage «rabbi-yochanan-b-napacha» = true ∧
     inPassage «rabbi-yehoshua-b-levi» = true ∧
     inPassage «rabbi-eliezer-b-hyrcanus» = true ∧
     inPassage «rabbi-yehoshua-b-hananyah» = true ∧
     inPassage «bar-kappara» = true ∧
     (words.drop 99).take 9 = ["אֶלָּא", "רִבִּי", "יְהוֹשֻׁעַ", "בֶּן", "לֵוִי", "כְּהָדָא", "דְתַנֵּי", "בַּר", "קַפָּרָא."] ∧
     (words.drop 135).take 8 = ["כֵּיוָן", "שֶׁזּוֹ", "וָזוֹ", "לְשׁוּם", "קְדוּשַּׁת", "יִשְׂרָאֵל", "עָלַת", "לוֹ."]) ∧
    (strict c e true ≠ strict c e false ↔ c = true ∧ e = false) := by
  refine ⟨by decide, ?_⟩
  cases c <;> cases e <;> decide

end Talmud.BarKapparaAndTheUnrecordedImmersion
