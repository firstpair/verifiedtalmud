import VerifiedTalmud.Catalog
/-! 7:7:2. For the two betrothal examples record the status of betrothal and that of the condition separately. Under the distinction in this teaching only the latter changes. In this explicit nonmonetary example the invalid condition does not undo the betrothal. No classification of additional marital rights is assumed. -/
namespace Talmud.MonetaryAndPersonalConditions
open Catalog

def words : List String := ["הלכה:", "זְאֵב", "אֶחָד", "אֵינוֹ", "אוֹנֶס", "כול׳.", "כָּל", "הַמַּתְנֶה", "עַל", "מַה", "שֶׁכָּתוּב", "בַּתּוֹרָה", "כול׳.", "תַּנֵּי.", "כָּל", "הַמַּתְנֶה", "עַל", "מַה", "שֶׁכָּתוּב", "בַּתּוֹרָה.", "תְּנַאי", "מָמוֹן", "תְּנָאוֹ", "קַיָים.", "תְּנַאי", "שֶׁאֵינוֹ", "שֶׁלְּמָמוֹן", "תְּנָאוֹ", "בָטֵל.", "כֵּיצַד.", "אָמַר", "לְאִשָׁה.", "הֲרֵי", "אַתְּ", "מְקוּדֶּשֶׁת", "לִי", "עַל", "מְנָת", "שֶׁאֵין", "לִיךְ", "עָלַי", "שְׁאֵר", "כְּסוּת", "וְעוֹנָה.", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "[וּתְנָייוֹ", "קַיָים.", "עַל", "מְנָת]", "שֶׁאִם", "מֵתִי", "לֹא", "תְהֵא", "זְקוּקָה", "לְיִיבּוּם.", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וּתְנָאוֹ", "בָטֵל."]

def resultOfCondition (monetary : Bool) := (true,monetary)

theorem textualCase (money : Bool) :
    ((words.drop 20).take 9 = ["תְּנַאי", "מָמוֹן", "תְּנָאוֹ", "קַיָים.", "תְּנַאי", "שֶׁאֵינוֹ", "שֶׁלְּמָמוֹן", "תְּנָאוֹ", "בָטֵל."]) ∧
    ((resultOfCondition money).1 = true ∧ (resultOfCondition money).2 = money) := by
  refine ⟨by decide, ?_⟩
  cases money <;> decide

theorem consequence  :
    ((words.drop 51).take 11 = ["שֶׁאִם", "מֵתִי", "לֹא", "תְהֵא", "זְקוּקָה", "לְיִיבּוּם.", "הֲרֵי", "זוֹ", "מְקוּדֶּשֶׁת", "וּתְנָאוֹ", "בָטֵל."]) ∧
    (resultOfCondition false = (true,false)) := by
  refine ⟨by decide, ?_⟩
  decide

end Talmud.MonetaryAndPersonalConditions
