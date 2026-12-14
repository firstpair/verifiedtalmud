import VerifiedTalmud.Catalog
/-! 5:5:2–3. The first flag marks a witness, the second that he argued for acquittal. Following Rebbi Joḥanan: nowhere is a witness made a judge, whatever he argued. In civil cases the greatest of the judges declares it; in capital cases it is not declared. -/
namespace Talmud.WitnessWhoPleadsForAcquittal
open Catalog

def paragraph2 : List String := ["הלכה:", "אִם", "מָצְאוּ", "לוֹ", "זְכוּת", "פְּטָרוהוּ", "כול׳.", "תַּנֵּי.", "אֶחָד", "מִן", "הָעֵדִים", "שֶׁאָמַר.", "יֵשׁ", "לִי", "לְלַמֵּד", "עָלָיו", "זְכוּת.", "וּבָא", "חֲבֵירוֹ", "וְסִיְיעוֹ", "וּבָא", "חֲבֵירוֹ", "וְסִיְיעוֹ.", "אֶת", "מִי", "מְמַנִּין.", "לָרִאשׁוֹן", "לַשֵּׁינִי", "לִשְׁנֵיהֶן.", "נִישְׁמְעִינָהּ", "מֵהָדָא", "דְרִבִּי", "יוֹחָנָן.", "וְהוּא", "שֶׁנִּזְדַּכֶּה", "מִפִּי", "עַצְמוֹ", "אֵין", "מוֹשִׁיבִין", "אוֹתוֹ", "דַיָין.", "הֲרֵי", "שֶׂנִּזְדַּכֶּה", "מִפִּי", "עַצְמוֹ", "וְנִמְצָא", "עֵד", "וְדַיָין", "לֹא", "מָצִינוּ", "עֵד", "נַעֲשֶׂה", "דַיָין."]
def paragraph3 : List String := ["אוֹמְרִים", "בְּדִינֵי", "מָמוֹנוֹת.", "נִזְדַּקֲּן", "הַדִּין.", "[וְאֵין", "אוֹמְרִין", "בְּדִינֵי", "נְפָשׁוֹת", "נִזְדַּקֲּן", "הַדִּין.]", "וְהַגָּדוֹל", "שֶׁבַּדַּיָינִין", "אוֹמֵר.", "נִזְדַּקֲּן", "הַדִּין."]

def words : List String := paragraph2 ++ paragraph3
abbrev mayJudge (witness pleaded : Bool) := !witness
abbrev declaresAged (civil greatest : Bool) := civil && greatest

def inPassage (p : Person) : Bool :=
  if p = «rabbi-yochanan-b-napacha» then decide ((words.drop 31).take 2 = ["דְרִבִּי", "יוֹחָנָן."]) else
  false

theorem textualCase (p : Bool) :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 48).take 5 = ["לֹא", "מָצִינוּ", "עֵד", "נַעֲשֶׂה", "דַיָין."]) ∧
    (mayJudge true p = false ∧ mayJudge false p = true) := by
  refine ⟨by decide, ?_⟩
  cases p <;> decide

theorem consequence  :
    (inPassage «rabbi-yochanan-b-napacha» = true ∧
     (words.drop 64).take 3 = ["וְהַגָּדוֹל", "שֶׁבַּדַּיָינִין", "אוֹמֵר."]) ∧
    (declaresAged true true = true ∧ declaresAged false true = false ∧ declaresAged true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.WitnessWhoPleadsForAcquittal
