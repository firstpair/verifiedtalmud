import VerifiedTalmud.Catalog
/-! 6:4:3–4. The flags mark a caravan, a ship and a hired wagon or ship. A caravan attacked by troops, or a ship lightened in a storm, shares by money and not by persons. The first flag marks a scout sent ahead, the second a hired wagon or ship. Then the cost is shared by persons. The paragraphs name no one. -/
namespace Talmud.CaravanAndShipLosses
open Catalog

def paragraph3 : List String := ["שְׁיָירָה", "שֶׁנָּפַל", "עָלֶיהָ", "גַיִיס", "מְחַשְּׁבִין", "לְפִי", "מָמוֹן", "וְלֹא", "לְפִי", "נְפָשׁוֹת.", "שָׁלְחוּ", "לִפְנֵיהֶן", "תַּיָיר", "מְחַשְּׁבִין", "לְפִי", "נְפָשׁוֹת.", "אֵין", "מְשַׁנִּין", "עַל", "הַמִּנְהַג", "שֶׁלַּשְּׁיָירָה."]
def paragraph4 : List String := ["סְפִינָה", "שֶׁעָמַד", "עָלֶיהָ", "נַחְשׁוֹל", "וְהֵיקַל", "מִמַּשּׂוֹאָהּ", "מְחַשְּׁבִין", "לְפִי", "מַשֹּאוּי", "וּלְפִי", "מָמוֹן", "וְלֹא", "לְפִי", "נְפָשׁוֹת.", "אֲבָל", "הַשּׂוֹכֵר", "מֵחֲבֵירוֹ", "קָרוֹן", "אוֹ", "סְפִינָה", "מְחַשְּׁבִין", "לְפִי", "מַשּׂאוּי", "וּלְפִי", "נְפָשׁוֹת", "וְלֹא", "לְפִי", "מָמוֹן."]

def words : List String := paragraph3 ++ paragraph4
abbrev byMoney (caravan ship hired : Bool) := (caravan || ship) && !hired
abbrev byLives (scoutSent hired : Bool) := scoutSent || hired

theorem textualCase (h : Bool) :
    ((words.drop 4).take 5 = ["מְחַשְּׁבִין", "לְפִי", "מָמוֹן", "וְלֹא", "לְפִי"]) ∧
    (byMoney true false false = true ∧ byMoney false true h = !h) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

theorem consequence (h : Bool) :
    ((words.drop 41).take 5 = ["מְחַשְּׁבִין", "לְפִי", "מַשּׂאוּי", "וּלְפִי", "נְפָשׁוֹת"]) ∧
    (byLives true h = true ∧ byLives false true = true ∧ byLives false false = false) := by
  refine ⟨by decide, ?_⟩
  cases h <;> decide

end Talmud.CaravanAndShipLosses
