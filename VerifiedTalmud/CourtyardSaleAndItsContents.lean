import VerifiedTalmud.Catalog
/-! 4:4:1. Items 0 to 3 are houses, cisterns, ditches and caves; 4 is the bath house, 5 the olive press, 6 and above movables. Without further words the fixtures are sold and the movables are not. The flag marks the words it and all it contains. Either way the bath house and the olive press are not sold. Rebbi Lazar, who says only the airspace is sold, is not named: the Bavli mishna reads Rabbi Eliezer and the spelling does not settle which Sage is meant. -/
namespace Talmud.CourtyardSaleAndItsContents
open Catalog

def words : List String := ["משנה:", "הַמּוֹכֵר", "אֶת", "הֶחָצֵר", "מָכַר", "בָּתִּים", "בּוֹרוֹת", "שִׁיחִין", "וּמְעָרוֹת", "אֲבָל", "לֹא", "אֶת", "הַמִּטַּלְטְּלִין.", "בִּזְמַן", "שֶׁאָמַר", "לוֹ", "הִיא", "וְכָל", "מַה", "שֶׁבְּתוֹכָהּ", "הֲרֵי", "כולָּן", "מְכוּרִין.", "בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "לֹא", "מָכַר", "לֹא", "אֶת", "הַמֶּרְחָץ", "וְלֹא", "אֶת", "בֵּית", "הַבַּד", "שֶׁבְּתוֹכָהּ.", "רִבִּי", "לִעֶזֶר", "אוֹמֵר", "הַמּוֹכֵר", "אֶת", "הֶחָצֵר", "לֹא", "מָכַר", "אֶלָּא", "אֲוֵירָהּ", "שֶׁל", "חָצֵר."]

abbrev sold (item : Nat) (allItContains : Bool) : Bool := if item ≤ 3 then true else if item ≤ 5 then false else allItContains

theorem textualCase  :
    ((words.drop 1).take 12 = ["הַמּוֹכֵר", "אֶת", "הֶחָצֵר", "מָכַר", "בָּתִּים", "בּוֹרוֹת", "שִׁיחִין", "וּמְעָרוֹת", "אֲבָל", "לֹא", "אֶת", "הַמִּטַּלְטְּלִין."]) ∧
    (sold 3 false = true ∧ sold 6 false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (a : Bool) :
    ((words.drop 23).take 14 = ["בֵּין", "כָּךְ", "וּבֵין", "כָּךְ", "לֹא", "מָכַר", "לֹא", "אֶת", "הַמֶּרְחָץ", "וְלֹא", "אֶת", "בֵּית", "הַבַּד", "שֶׁבְּתוֹכָהּ."]) ∧
    (sold 4 a = false ∧ sold 5 a = false) := by
  refine ⟨by decide, ?_⟩
  cases a <;> decide

end Talmud.CourtyardSaleAndItsContents
