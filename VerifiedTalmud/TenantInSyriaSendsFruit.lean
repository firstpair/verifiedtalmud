import VerifiedTalmud.Catalog
/-! 6:8:4–5. The first flag marks the rule stated before, the second that most of what he brings in is his own. Without that, the rule does not apply. The first flag marks that this kind is found on the market, the second that he said it was tithed. Then his word is accepted as for market produce. -/
namespace Talmud.TenantInSyriaSendsFruit
open Catalog

def paragraph4 : List String := ["אָמַר", "רִבִּי", "בּוּן", "בַּר", "חִיָיא", "וְהוּא", "שֶׁיְּהֵא", "רוֹב", "מִכְנָסוֹ", "מִשֶּׁלּוֹ."]
def paragraph5 : List String := ["יִשְׂרָאֵל", "שֶׁהָיָה", "לוֹ", "אָרִיס", "בְּסוּרִיָּא", "וְשִׁילַּח", "לוֹ", "פֵּירוֹת", "וְאָמַר", "הֲרֵי", "אֵילּוּ", "מְעוּשָּׂרִין.", "אֲנִי", "אוֹמֵר", "מִן", "הַשּׁוּק", "לָקַח", "וְהוּא", "שֶׁיְּהֵא", "אוֹתוֹ", "הַמִּין", "מָצוּי", "בַשּׁוּק.", "לֹא", "סוֹף", "דָּבָר", "בְּשֶׁאֵין", "לוֹ", "מֵאוֹתוֹ", "הַמִּין", "לְתוֹךְ", "שָׂדֵהוּ", "אֶלָּא", "אֲפִילוּ", "יֵשׁ", "לוֹ", "מֵאוֹתוֹ", "הַמִּין", "לְתוֹךְ", "שָׂדֵהוּ", "מִכֵּיוָן", "שֶׁאוֹתוֹ", "הַמִּין", "מָצוּי", "בַשּׁוּק", "מוּתָּר."]

def words : List String := paragraph4 ++ paragraph5
abbrev ruleApplies (statedRule mostOwn : Bool) : Bool := statedRule && mostOwn
abbrev presumeMarket (sameKindOnMarket claimedTithed : Bool) : Bool := sameKindOnMarket && claimedTithed

def inPassage (p : Person) : Bool :=
  if p = «rebbi-abun-b-rebbi-hiyya» then decide ((words.drop 2).take 1 = ["בּוּן"]) else
  false

theorem textualCase  :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 5).take 4 = ["וְהוּא", "שֶׁיְּהֵא", "רוֹב", "מִכְנָסוֹ"]) ∧
    (ruleApplies true false = false) := by
  refine ⟨by decide, ?_⟩
  decide

theorem consequence (c : Bool) :
    (inPassage «rebbi-abun-b-rebbi-hiyya» = true ∧
     (words.drop 27).take 5 = ["וְהוּא", "שֶׁיְּהֵא", "אוֹתוֹ", "הַמִּין", "מָצוּי"]) ∧
    (presumeMarket true c = c) := by
  refine ⟨by decide, ?_⟩
  cases c <;> decide

end Talmud.TenantInSyriaSendsFruit
